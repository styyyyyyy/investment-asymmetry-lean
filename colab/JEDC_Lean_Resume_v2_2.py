#@title 运行 JEDC v2.2的 Lean 检查，完成后下载日志
from pathlib import Path
import hashlib, os, platform, shutil, subprocess, sys, tempfile, time, json, re

# 工程仅包含 Lean 源码、依赖锁定文件和原检查脚本。内容可在本单元末尾查阅。
def check_lean_project(source):
    cloud = Path("/content")
    report = cloud/"Lean-check-v2.2.txt"
    complete=False
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS="1", GIT_TERMINAL_PROMPT="0", NO_COLOR="1",
               GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.version",
               GIT_CONFIG_VALUE_0="HTTP/1.1")
    with report.open("w",encoding="utf-8") as log:
        def say(line):
            print(line, flush=True)
            print(line, file=log, flush=True)

        def run(*cmd):
            say("$ " + " ".join(cmd))
            last = 0
            with subprocess.Popen(cmd, cwd=project, env=env, text=True,
                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                      errors="replace") as task:
                for row in task.stdout:
                    row = row.rstrip()
                    if not row:
                        continue
                    # 保留完整日志，屏幕上减少进度行。
                    print(row, file=log, flush=True)
                    now = time.monotonic()
                    if "error" in row.lower() or "failed" in row.lower() or now-last > 4 or row.startswith(("+ ", "Lean ", "Lake ", "Axiom audit")):
                        print(row,flush=True)
                        last = now
                code = task.wait()
            if code:
                raise subprocess.CalledProcessError(code,cmd)
        stage="准备运行环境"
        try:
            say("JEDC v2.2 | IA | " + platform.system() + " " + platform.machine())
            if platform.system() != "Linux" or platform.machine() != "x86_64":
                raise RuntimeError("请选择 Colab 托管的标准 Linux CPU 运行时。")
            fingerprint=hashlib.sha256(json.dumps(source,sort_keys=True).encode()).hexdigest()
            say("Project SHA-256 (JSON) " + fingerprint)
            if fingerprint!="7f195a0f8b36532a64512b3705900f06c23aa13b073b97314add91d25448172e":
                raise ValueError("工程内容与 v2.2 不一致。")
            oldroot=cloud/"JEDC-v2-06031950b9ee"
            if not (oldroot/"lean-4.29.0-linux/bin/lean").is_file():
                oldroot=cloud/"JEDC-v2.1-19a04438421a"
            root=cloud/("JEDC-v2.2-"+fingerprint[:12])
            project=root/"project"
            project.mkdir(parents=True,exist_ok=True)
            for name,content in source.items():
                f=project/name
                f.parent.mkdir(parents=True,exist_ok=True)
                if not f.is_file() or f.read_text()!=content:
                    f.write_text(content,encoding="utf-8")
            version="4.29.0"
            assert source["lean-toolchain"].strip()=="leanprover/lean4:v"+version
            say("Mathlib " + next(x["rev"] for x in json.loads(source["lake-manifest.json"])["packages"] if x["name"]=="mathlib"))
            say("Free disk GiB = %.1f"%(shutil.disk_usage(root).free/2**30))
            stage="1/3 准备 Lean 4.29.0"
            say(stage+"。工具链只下载到云端。")
            toolchain=root/"lean-4.29.0-linux"
            prev=oldroot/toolchain.name
            if (prev/"bin/lean").is_file() and (prev/"bin/lake").is_file():
                toolchain=prev
                say("复用当前会话中的 Lean。")
            if not (toolchain/"bin/lean").is_file():
                if not shutil.which("zstd"):
                    run("apt-get","-qq","update")
                    run("apt-get","-qq","install","-y","zstd")
                with tempfile.TemporaryDirectory(dir=root) as temp:
                    archive=Path(temp)/"lean-4.29.0-linux.tar.zst"
                    for url in ("https://releases.lean-lang.org/lean4/v4.29.0/",
                                "https://github.com/leanprover/lean4/releases/download/v4.29.0/"):
                        try:
                            run("curl","-fL","--proto","=https","--proto-redir","=https",
                                "--http1.1","--retry","2","--retry-all-errors",
                                "--connect-timeout","25","--max-time","900",
                                "-o",str(archive),url+archive.name)
                            run("zstd","-tq",str(archive))
                            break
                        except subprocess.CalledProcessError:
                            if "github.com" in url:
                                raise
                            say("首次下载失败，改用同一版本的 GitHub 官方发布地址。")
                    run("tar","--zstd","-xf",str(archive),"-C",temp,"--no-same-owner")
                    (Path(temp)/toolchain.name).rename(toolchain)
            env["PATH"]=str(toolchain/"bin")+os.pathsep+env["PATH"]
            leanver=subprocess.check_output(["lean","--version"],cwd=project,env=env,text=True)
            say(leanver.strip())
            if not re.search(r'version 4\.29\.0\b',leanver):
                raise RuntimeError("工具链版本不符，停止。")
            run("lake","--version")
            stage="2/3 下载 Mathlib 和依赖缓存"
            packages=project/".lake/packages"
            packages.parent.mkdir(exist_ok=True)
            previous=oldroot/"project"
            cachefile=Path("mathlib/.lake/build/lib/lean/Mathlib.olean")
            if not packages.exists() and not packages.is_symlink() and (previous/".lake/packages"/cachefile).is_file():
                if all((previous/x).is_file() and (previous/x).read_bytes()==(project/x).read_bytes()
                       for x in ["lean-toolchain","lakefile.toml","lake-manifest.json"]):
                    packages.symlink_to(previous/".lake/packages",target_is_directory=True)
                    say("缓存与上一版共用。修订后的工程使用独立目录。")
            if (packages/cachefile).is_file():
                say("2/3 使用已解压的 Mathlib 缓存。")
            else:
                say(stage+"。首次运行需要等待。")
                run("lake","exe","cache","get")
            stage="3/3 编译 IA、审计公理、用 leanchecker 重放"
            say(stage)
            run("bash","-x","scripts/check")
            complete=True
            say("exit=0 | 三项检查通过。范围限于提交的 Lean 语句及其显式假设，不能据此声称整篇论文已形式化。")
        except (Exception,KeyboardInterrupt) as ex:
            say("检查未完成或未通过 | "+stage)
            say(type(ex).__name__+" "+str(ex))
            if stage.startswith("3/3") and isinstance(ex,subprocess.CalledProcessError) and "+ lake build" in report.read_text() and "+ lake env lean Audit.lean" not in report.read_text():
                say("补充诊断：按依赖顺序合并源文件，以便一次收集下游报错。此步骤不改变构建结果。")
                try:
                    merged=["import Mathlib"]
                    loc={}
                    for entry in source["IA.lean"].splitlines():
                        if not entry.startswith("import IA."):
                            continue
                        mod=entry.split()[1].replace(".","/")+".lean"
                        for no,line in enumerate(source[mod].splitlines(),1):
                            if not line.startswith("import "):
                                loc[len(merged)+1]=(mod,no)
                                merged.append(line)
                        if "noncomputable section" in source[mod]:
                            merged.append("end")
                        merged.append("")
                    (project/"JEDCDiagnostic.lean").write_text("\n".join(merged)+"\n")
                    proc=subprocess.run(["lake","env","lean","-DautoImplicit=false","-DwarningAsError=true","JEDCDiagnostic.lean"],
                               cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                               text=True,errors="replace",timeout=900)
                    def original(m):
                        pos=loc.get(int(m.group(1)))
                        return ("%s:%s:" % pos) if pos else m.group(0)
                    for s in proc.stdout.splitlines():
                        say(re.sub(r"JEDCDiagnostic\.lean:(\d+):",original,s))
                    say("附加诊断结束，以下状态取自正式检查。")
                except (Exception,KeyboardInterrupt) as diag:
                    say("附加诊断未完成 "+str(diag))
            say("exit="+str(getattr(ex,"returncode",1)))
            print("请把 Lean-check-v2.2.txt 发回对话。修复前不必反复运行。")
    download=report
    if complete:
        try:
            import zipfile
            artifacts=[Path(".lake/build/lib/lean")/Path(n).with_suffix(".olean")
                       for n in source if n.startswith("IA/") or n=="IA.lean"]
            bundle=cloud/"JEDC_Lean_Result_v2_2.zip"
            records=[]
            for name in list(source)+artifacts:
                item=project/name
                if not item.is_file() or not item.stat().st_size:
                    raise RuntimeError(str(name))
                if name in source and item.read_bytes()!=source[name].encode():
                    raise RuntimeError("源文件与运行输入不一致 "+str(name))
                records.append((str(name),item))
            records.append((report.name,report))
            with zipfile.ZipFile(bundle,"w",zipfile.ZIP_DEFLATED) as z:
                hashes=[]
                for name,path in records:
                    data=path.read_bytes()
                    z.writestr(name,data)
                    hashes.append(hashlib.sha256(data).hexdigest()+"  "+name)
                z.writestr("SHA256SUMS",chr(10).join(hashes)+chr(10))
            with zipfile.ZipFile(bundle) as z:
                if z.testzip() is not None:
                    raise RuntimeError("ZIP 校验失败")
            download=bundle
        except Exception as err:
            print("无法打包编译产物，将下载日志。",err)
    print("若未自动下载，请在左侧文件栏下载",download.name)
    try:
        from google.colab import files
        files.download(str(download))
    except Exception:
        print("文件已保存在",download)

# 下方是实际检查的源码。
source = {
'Audit.lean': r'''import IA
import Lean.Util.CollectAxioms

/-! # Transitive axiom audit for the public IA namespace -/

open Lean Elab Command in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  -- Shared dependencies only need one traversal of the checked environment.
  let mut checked : CollectAxioms.State := {}
  let mut count := 0
  for (name, info) in env.constants.toList do
    let isProof := match info with
      | .thmInfo _ | .axiomInfo _ => true
      | _ => false
    if (`IA).isPrefixOf name && isProof then
      let (_, next) := ((CollectAxioms.collect name).run env).run checked
      let unexpected := next.axioms.filter fun n => !allowed.contains n
      unless unexpected.isEmpty do
        throwError "axiom audit failed for {name}: {unexpected}"
      checked := next
      count := count + 1
  if count == 0 then throwError "axiom audit did not find any IA theorems"
  logInfo m!"Axiom audit passed for {count} IA theorems and axiom declarations."
''',
'IA.lean': r'''import IA.Model
import IA.Static
import IA.Stopping
import IA.Comparison
import IA.Discrete
import IA.Asymmetry
import IA.TerminalTail
import IA.Envelope
import IA.FiniteExit
import IA.BoundaryProof
''',
'IA/Asymmetry.lean': r'''import IA.Stopping

/-! Conditional assembly of Proposition 4 at a fixed pre-horizon state.
The two probabilistic inputs are the stopped-moment estimates and the
asymmetric exit expansion. Neither is postulated as a global constant. -/
noncomputable section
open Set Filter Topology
namespace IA

theorem lower_boundary {h g : ℝ → ℝ} {R s a S T d A : ℝ}
    (hs : 2*a < s) (ha : 0 < a) (hS : 0 < S) (ht : 0 ≤ T)
    (hd : 0 < d) (hA : 0 < A) (far : s^4*T ≤ 2*a*S*d^2)
    (hc : Continuous h) (hm : Monotone h) (major : ∀ x, g x ≤ h x)
    (flat : ∀ x, x ≤ R → g x = g R) (hg : g R = -A)
    (interior : ∀ x, R < x → g x < h x)
    (estimates : ∃ P M E L : ℝ, 0 ≤ E ∧ P*d^2 ≤ s^2*E ∧ M ≤ s^2*T*P ∧
      1 + a*E - M/(2*S) ≤ L ∧ h (R-d) ≤ g (R-d)*L)
    (exit : ∀ k : ℝ, 0 < k → ∃ r : ℝ → ℝ,
      Tendsto (fun e => r e/e^2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ),
        g R + (A*k/s^2 * (s*k/(2*(k+1))-a))*e^2 + r e ≤ h R) :
    ∃ b, R-d ≤ b ∧ b < R ∧ (∀ x, h x = g x ↔ x ≤ b) ∧
      (∀ x, b < x → g x < h x) := by
  have hL : R-d ≤ R := sub_le_self _ hd.le
  obtain ⟨P,M,E,L,he,hp,hM,htan,hvalue⟩ := estimates
  have hr := stop_far hS ht hd he hp hM htan far
  have hneg : g (R-d) < 0 := by
    rw [flat _ hL,hg]
    exact neg_lt_zero.mpr hA
  have hstop := le_antisymm (hvalue.trans (loss_to_stop hneg hr)) (major (R-d))
  apply lower_region hL hc hm major flat hstop
  intro x hx
  rcases hx.eq_or_lt with e | e
  · subst x
    let k := 2*a/(s-2*a)+1
    have h₀ : 0 < s := lt_trans (by positivity : 0 < 2*a) hs
    have h₁ : 0 < s-2*a := sub_pos.mpr hs
    have hk : 0 < k := by unfold k; positivity
    have hk' : 2*a/(s-2*a) < k := by unfold k; linarith
    obtain ⟨r,hr',hf⟩ := exit k hk
    have co := mul_pos (div_pos (mul_pos hA hk) (pow_pos h₀ 2))
      (positive_exit_gain hs hk hk')
    exact strict_continuation co hr' hf
  · exact interior x e

theorem terminal_stop {ι : Type*} (f : ι → ℝ) (V g : ℝ)
    (value : IsLUB (range f) V) (now : g ≤ V)
    (supermartingale : ∀ i, f i ≤ g) : V = g := by
  apply le_antisymm _ now
  apply value.2
  rintro _ ⟨i,rfl⟩
  exact supermartingale i

end IA
''',
'IA/BoundaryProof.lean': r'''import IA.FiniteExit

/-! A direct finite-exit route to Proposition 4. Choose e = η in the note.
Stochastic premises are per rule and per feasible exit strategy. -/
noncomputable section
open Set Filter Topology
namespace IA

theorem log_after_horizon {a s t : ℝ} (hs : 0 < s) (ha : s ≤ 2*a) (ht : 0 ≤ t) :
    1 ≤ Real.exp (a*t-Real.log (1+s*t)/2) := by
  apply Real.one_le_exp_iff.mpr
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+s*t)
  linarith [mul_le_mul_of_nonneg_right ha ht]

theorem one_step_stop {a s t L r : ℝ} (hs : 0 < s) (ha : s ≤ 2*a)
    (ht : 0 ≤ t) (hr : r < 0)
    (normal : Real.exp (a*t-Real.log (1+s*t)/2) ≤ L) : r*L ≤ r :=
  loss_to_stop hr ((log_after_horizon hs ha ht).trans normal)

theorem choose_exit {s a T : ℝ} (hs : 2*a < s) (ha : 0 < a) (hT : 0 < T) :
    ∃ k η : ℝ, 0 < k ∧ 0 < η ∧ η < T ∧
    a*Real.exp (a*η)*(2*s+(k*η)^2)+(k*η)^2/η < k/(1+k)*(variance s η)^2 := by
  let k := 2*a/(s-2*a)+1
  have h0 : 0 < s := lt_trans (by positivity : 0 < 2*a) hs
  have h1 : 0 < s-2*a := sub_pos.mpr hs
  have hk : 0 < k := by unfold k; positivity
  have hk' : 2*a/(s-2*a) < k := by unfold k; linarith
  have hbase : 2*a*s < k/(1+k)*s^2 := by
    have h2 := (div_lt_iff₀ h1).mp hk'
    have h3 : 2*a*(1+k) < k*s := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 1+k)]
    linarith [mul_lt_mul_of_pos_right h3 h0]
  let margin := fun t : ℝ => k/(1+k)*(variance s t)^2 -
    (a*Real.exp (a*t)*(2*s+(k*t)^2)+k^2*t)
  have hm : 0 < margin 0 := by
    simp only [margin,variance,mul_zero,add_zero,div_one,Real.exp_zero,mul_one]
    linarith
  have hc : ContinuousAt margin 0 := by
    unfold margin variance
    fun_prop (disch := simp)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < margin t :=
    hc.continuousWithinAt.eventually (Ioi_mem_nhds hm)
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)
  obtain ⟨t,ht,ht',hmt⟩ := (hp.and (hb.and he)).exists
  refine ⟨k,t,hk,ht,ht',?_⟩
  have heq : (k*t)^2/t = k^2*t := by
    field_simp
  rw [heq]
  exact sub_pos.mp hmt

/-- D is expected elapsed time, P is the probability of the time cap, M and Z
are the positive-part and total second moments, and L is relative loss. -/
theorem boundary_from_rules {ι : Type*} {h g : ℝ → ℝ} {f : ι → ℝ}
    {R s a S T d : ℝ} (hs : 2*a < s) (ha : 0 < a) (hS : 0 < S)
    (ht : 0 < T) (hd : 0 < d) (far : s^4*T ≤ 2*a*S*d^2)
    (hc : Continuous h) (hm : Monotone h) (major : ∀ x, g x ≤ h x)
    (flat : ∀ x, x ≤ R → g x = g R) (hg : g R < 0)
    (interior : ∀ x, R < x → g x < h x)
    (lub : IsLUB (range f) (h (R-d)))
    (rules : ∀ i, ∃ P M E L : ℝ, 0 ≤ E ∧ P*d^2 ≤ s^2*E ∧ M ≤ s^2*T*P ∧
      1+a*E-M/(2*S) ≤ L ∧ f i = g (R-d)*L)
    (exits : ∀ k η : ℝ, 0 < k → 0 < η → η < T →
      ∃ D P M Z L : ℝ, 0 < D ∧ η*P ≤ D ∧ (variance s η)^2*D ≤ Z ∧
      k/(1+k)*Z - (k*η)^2*P ≤ M ∧
      M/(2*s+(k*η)^2)-a*Real.exp (a*η)*D ≤ 1-L ∧ g R*L ≤ h R) :
    ∃ b, R-d ≤ b ∧ b < R ∧ (∀ x, h x = g x ↔ x ≤ b) ∧
      (∀ x, b < x → g x < h x) := by
  have hL : R-d ≤ R := sub_le_self _ hd.le
  have hn : g (R-d) < 0 := by rw [flat _ hL]; exact hg
  have he := stop_from_rules hS ht.le hd hn far lub (major _) rules
  apply lower_region hL hc hm major flat he
  intro x hx
  rcases hx.eq_or_lt with hxr | hxr
  · subst x
    obtain ⟨k,η,hk,hη,hT,choice⟩ := choose_exit hs ha ht
    obtain ⟨D,P,M,Z,L,hD,cap,hv,hp,hl,feas⟩ := exits k η hk hη hT
    have hs0 : 0 < s := lt_trans (by positivity : 0 < 2*a) hs
    have hlt := finite_gain hs0 hk hη hD cap hv hp hl choice
    have hgain := mul_lt_mul_of_neg_left hlt hg
    rw [mul_one] at hgain
    exact hgain.trans_le feas
  · exact interior x hxr

end IA
''',
'IA/Comparison.lean': r'''import IA.Static
import IA.Stopping

/-! Comparison of static and dynamic policies, after filtering. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace IA

theorem nonentry {ι : Type*} (stat : ℝ → ℝ) (dyn : ι → ℝ)
    (embed : ∀ q, 0 < q → ∃ i, stat q ≤ dyn i)
    (decline : ∀ i, dyn i ≤ stat 0) : ∀ q, 0 < q → stat q ≤ stat 0 := by
  intro q hq
  obtain ⟨i,h⟩ := embed q hq
  exact h.trans (decline i)

theorem exit_bounds {S D : Set ℝ} {c : ℝ} (h : D ⊆ S) (hc : c ∈ D)
    (hs : ∀ x ∈ S, 0 ≤ x) : sInf S ≤ sInf D ∧ sInf D ≤ c := by
  have hb : BddBelow S := ⟨0,hs⟩
  exact ⟨le_csInf ⟨c,hc⟩ (fun _ hx => csInf_le hb (h hx)),
    csInf_le (hb.mono h) hc⟩

theorem static_cut {d : ℝ → ℝ} {q b : ℝ} (hd : StrictAntiOn d (Ioi 0))
    (hq : 0 < q) (hb : 0 < b) (zero : d q = 0) (sign : d b ≤ 0) : q ≤ b := by
  by_contra! hn
  have h := hd hb hq hn
  linarith

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem rule_order {b t : Ω → ℝ} {a d : ℝ} (had : a ≤ d)
    (ht : ∀ᵐ ω ∂μ, 0 ≤ t ω) (hb : ∀ᵐ ω ∂μ, b ω ≤ 0)
    (ia : Integrable (fun ω => Real.exp (a*t ω)*b ω) μ)
    (id' : Integrable (fun ω => Real.exp (d*t ω)*b ω) μ) :
    (∫ ω, Real.exp (d*t ω)*b ω ∂μ) ≤ ∫ ω, Real.exp (a*t ω)*b ω ∂μ := by
  apply integral_mono_ae id' ia
  filter_upwards [ht,hb] with ω ht' hb'
  exact cost_order had ht' _ hb'

theorem zero_quantity {τ : Ω → ℝ} (hi : Integrable τ μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω) (zero : (∫ ω, τ ω ∂μ) = 0) :
    τ =ᵐ[μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hn hi).mp zero

variable [IsProbabilityMeasure μ]

theorem quantity_bounds {τ : Ω → ℝ} {Q : ℝ} (hi : Integrable τ μ)
    (hl : ∀ᵐ ω ∂μ, 0 ≤ τ ω) (hu : ∀ᵐ ω ∂μ, τ ω ≤ Q) :
    0 ≤ (∫ ω, τ ω ∂μ) ∧ (∫ ω, τ ω ∂μ) ≤ Q := by
  refine ⟨integral_nonneg_of_ae hl, ?_⟩
  have h := integral_mono_ae hi (integrable_const Q) hu
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

/-- Survival on A forces the full horizon. No independence of τ and A is used. -/
theorem survival_bound {τ : Ω → ℝ} {A : Set Ω} {Q : ℝ}
    (hA : MeasurableSet A) (hi : Integrable τ μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω) (hs : ∀ᵐ ω ∂μ, ω ∈ A → τ ω = Q) :
    Q * μ.real A ≤ ∫ ω, τ ω ∂μ := by
  have h : (∫ ω, A.indicator (fun _ => Q) ω ∂μ) ≤ ∫ ω, τ ω ∂μ := by
    apply integral_mono_ae ((integrable_const Q).indicator hA) hi
    filter_upwards [hn,hs] with ω hω e
    by_cases hx : ω ∈ A
    · rw [indicator_of_mem hx, e hx]
    · rw [indicator_of_notMem hx]
      exact hω
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

theorem comparison {τ : Ω → ℝ} {q Q p : ℝ} {A : Set Ω} {d : ℝ → ℝ}
    (hq : 0 ≤ q) (hi : Integrable τ μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hA : MeasurableSet A) (href : μ.real A = 2*p-1)
    (survive : 0 < q → ∀ᵐ ω ∂μ, ω ∈ A → τ ω = Q)
    (hd : StrictAntiOn d (Ioi 0)) (foc : 0 < q → d q = 0)
    (hb : 0 < Q*(2*p-1)) (hs : d (Q*(2*p-1)) ≤ 0) :
    q ≤ ∫ ω, τ ω ∂μ := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    exact integral_nonneg_of_ae hn
  · have hl := survival_bound hA hi hn (survive h)
    rw [href] at hl
    exact (static_cut hd h hb (foc h) hs).trans hl

end Probability

theorem high_prior {f b : ℝ → ℝ} {Q : ℝ}
    (ht : Tendsto b atTop (𝓝 0))
    (lower : ∀ᶠ m in atTop, Q-b m ≤ f m)
    (upper : ∀ᶠ m in atTop, f m ≤ Q) :
    Tendsto f atTop (𝓝 Q) := by
  have hl : Tendsto (fun m => Q-b m) atTop (𝓝 Q) := by
    simpa using (tendsto_const_nhds (x := Q)).sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds lower upper

theorem investment_gap {f g w a b : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hf : ∀ᶠ x in atTop, |f x-w x| ≤ a x)
    (hg : ∀ᶠ x in atTop, |g x-w x| ≤ b x) :
    Tendsto (fun x => f x-g x) atTop (𝓝 0) := by
  have hu : Tendsto (fun x => a x+b x) atTop (𝓝 0) := by simpa using ha.add hb
  have hl : Tendsto (fun x => -(a x+b x)) atTop (𝓝 0) := by simpa using hu.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hf,hg] with x h1 h2
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).2]
  · filter_upwards [hf,hg] with x h1 h2
    linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]

end IA
''',
'IA/Discrete.lean': r'''import IA.Model

/-! The three-period tree. The counterexample in OA.1 uses rational estimates. -/
namespace IA

theorem beta_three (a b : ℝ) :
    a*(a+1)*(a+2)+3*a*(a+1)*b+3*a*b*(b+1)+b*(b+1)*(b+2)
    = (a+b)*(a+b+1)*(a+b+2) := by ring

theorem beta_two (a b : ℝ) :
    a*(a+1)+2*a*b+b*(b+1) = (a+b)*(a+b+1) := by ring

theorem tree_dominance {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (z u d v e : ℝ) :
    max z (max (p*u+(1-p)*d) (p*v+(1-p)*e)) ≤
      max z (p*max u v + (1-p)*max d e) := by
  have hn := sub_nonneg.mpr hp'
  exact max_le_max le_rfl (max_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hn))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)))

theorem tangent_numbers :
    let z : ℝ := 11/10
    86/100 < 1/(2*z^10) + z^2/3 + z^5/6 ∧
    0 < -5/(2*z^10) + z^2/3 + 5*z^5/12 ∧
    -5/(2*z^10) + z^2/3 + 5*z^5/12 < 12/100 ∧
    (3/4:ℝ)*(2/3)^5+3/8 < 48/100 := by norm_num

theorem tangent_lower {w t L D y : ℝ} (hw : 0 ≤ w) (ht : t < 1/5)
    (hl : 86/100 < L) (hd : 0 < D) (hd' : D < 12/100)
    (tangent : L+D*(w-t) ≤ y) : 83/100 < y := by
  linarith [mul_nonneg hd.le hw, mul_lt_mul_of_pos_left ht hd]

theorem discrete_strict {u v : ℝ} (hu : 83/100 ≤ u) (hv : v ≤ 48/100) :
    (101/100)^2*(2+v)/3 < min 1 ((101/100)*(1+u)/2) := by
  apply lt_min
  · linarith
  · linarith

end IA
''',
'IA/Envelope.lean': r'''import IA.Stopping

/-! Verification step for an optimal stopping argument.
The index i denotes an admissible rule, not a deterministic time. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace IA

/-- On a discrete grid the stopped inequalities are library results.
The parameter N bounds both stopping times, including every sample point. -/
theorem grid_sampling {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {F : Filtration ℕ m} [SigmaFiniteFiltration μ F]
    {f : ℕ → Ω → ℝ} {σ τ : Ω → WithTop ℕ} {N : ℕ}
    (hf : Submartingale f F μ) (hσ : IsStoppingTime F σ)
    (hτ : IsStoppingTime F τ) (hle : σ ≤ τ) (hb : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    (∫ ω, stoppedValue f σ ω ∂μ) ≤ ∫ ω, stoppedValue f τ ω ∂μ :=
  hf.expected_stoppedValue_mono hσ hτ hle hb

/-- Finite-grid expectation inequalities extend by convergence of both integrals. -/
theorem sampling_limit {x y : ℕ → ℝ} {a b : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (le : ∀ n, x n ≤ y n) : a ≤ b :=
  le_of_tendsto_of_tendsto hx hy (Eventually.of_forall le)

/-- Stopped reward equality at first contact and the stopped supermartingale
upper bound give the exact maximum over all admissible rules. -/
theorem envelope_contact {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : ι → Ω → ℝ} {B : ℝ} {star : ι}
    (iy : ∀ i, Integrable (Y i) μ) (iz : ∀ i, Integrable (Z i) μ)
    (major : ∀ i, Y i ≤ᵐ[μ] Z i)
    (sampling : ∀ i, (∫ ω, Z i ω ∂μ) ≤ B)
    (touch : Y star =ᵐ[μ] Z star)
    (fair : (∫ ω, Z star ω ∂μ) = B) :
    (∫ ω, Y star ω ∂μ) = B ∧
    IsGreatest (range (fun i => ∫ ω, Y i ω ∂μ)) B := by
  have e : (∫ ω, Y star ω ∂μ) = B := (integral_congr_ae touch).trans fair
  refine ⟨e,⟨star,e⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (integral_mono_ae (iy i) (iz i) (major i)).trans (sampling i)

/-- Every optimizer contacts the envelope almost surely. -/
theorem optimal_contacts {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : Ω → ℝ} {B : ℝ} (iy : Integrable Y μ) (iz : Integrable Z μ)
    (major : Y ≤ᵐ[μ] Z) (sampling : (∫ ω, Z ω ∂μ) ≤ B)
    (attain : (∫ ω, Y ω ∂μ) = B) : Y =ᵐ[μ] Z := by
  have hle := integral_mono_ae iy iz major
  have hn : ∀ᵐ ω ∂μ, 0 ≤ (Z-Y) ω := by
    filter_upwards [major] with ω h
    exact sub_nonneg.mpr h
  have he : (∫ ω, (Z-Y) ω ∂μ) = 0 := by
    change (∫ ω, Z ω - Y ω ∂μ) = 0
    rw [integral_sub iz iy]
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (iz.sub iy)).mp he
  filter_upwards [hz] with ω h
  exact (sub_eq_zero.mp (show Z ω - Y ω = 0 from h)).symm

/-- A separate way to verify first contact using a sequence approaching the supremum.
Here a n is expected reward at the nth rule and b n the envelope expectation
after taking the later of that rule and first contact. -/
theorem first_contact_limit {a b : ℕ → ℝ} {V y : ℝ}
    (near : Tendsto a atTop (𝓝 V))
    (error : Tendsto (fun n => b n - a n) atTop (𝓝 0))
    (upper : ∀ n, b n ≤ y) (feasible : y ≤ V) : y = V := by
  have hb : Tendsto b atTop (𝓝 V) := by
    simpa only [sub_add_cancel, zero_add] using error.add near
  exact le_antisymm feasible (le_of_tendsto hb (Eventually.of_forall upper))

end IA
''',
'IA/FiniteExit.lean': r'''import IA.Asymmetry

/-! Finite-cap estimates in Sections 2 and 3 of the proof note.
The moment conditions use elapsed time. All bounds concern one starting state. -/
noncomputable section
open Set MeasureTheory
namespace IA

/-- C is 1 at the time cap and 0 on an earlier exit. -/
theorem exit_point {k e y C : ℝ} (hk : 0 < k) (he : 0 < e)
    (hlo : -e ≤ y) (hhi : y ≤ k*e)
    (hc : C = 1 ∨ (C = 0 ∧ (y = -e ∨ y = k*e))) :
    k/(1+k)*(y^2 + e*y) - (k*e)^2*C ≤ (max y 0)^2 := by
  have hd : 0 < 1+k := by positivity
  have ha : 0 ≤ k/(1+k) := (div_pos hk hd).le
  rcases hc with h | ⟨h,h'⟩
  · rw [h,mul_one]
    rcases le_total y 0 with hy | hy
    · have hl : y^2+e*y ≤ 0 := by
        linarith [mul_nonpos_of_nonpos_of_nonneg hy (show 0 ≤ y+e by linarith)]
      linarith [mul_nonpos_of_nonneg_of_nonpos ha hl, sq_nonneg (k*e), sq_nonneg (max y 0)]
    · have hl : y^2+e*y ≤ (k*e)^2+e*(k*e) := by
        linarith [mul_le_mul_of_nonneg_right hhi hy,
          mul_le_mul_of_nonneg_left hhi (mul_pos hk he).le,
          mul_le_mul_of_nonneg_left hhi he.le]
      have eq : k/(1+k)*((k*e)^2+e*(k*e)) = (k*e)^2 := by
        field_simp
        all_goals ring
      linarith [mul_le_mul_of_nonneg_left hl ha, sq_nonneg (max y 0)]
  · rw [h,mul_zero,sub_zero]
    rcases h' with h' | h'
    · rw [h',max_eq_right (neg_nonpos.mpr he.le)]
      exact le_of_eq (by ring)
    · rw [h',max_eq_left (mul_pos hk he).le]
      apply le_of_eq
      field_simp
      all_goals ring

/-- A lower bound on the fraction of eliminated loss. -/
theorem exp_relief {z : ℝ} (hz : 0 ≤ z) :
    z/(1+z) ≤ 1-Real.exp (-z) := by
  have h : 0 < 1+z := by positivity
  have he : 1+z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  rw [Real.exp_neg]
  have hi := one_div_le_one_div_of_le h he
  rw [one_div,one_div] at hi
  have hid : z/(1+z) = 1-(1+z)⁻¹ := by
    field_simp
    all_goals ring
  rw [hid]
  exact sub_le_sub_left hi 1

theorem relief_bound {m s u b : ℝ} (hm : 0 ≤ m) (hu : 0 < u)
    (hs : u ≤ s) (hb : m ≤ b) :
    m/(2*s+b) ≤ 1-Real.exp (-(m/(2*u))) := by
  have hp : 0 < 2*u+m := by positivity
  have hratio : m/(2*u+m) = (m/(2*u))/(1+m/(2*u)) := by
    have hx : 0 < 1+m/(2*u) := by positivity
    field_simp
  calc
    _ ≤ m/(2*u+m) := div_le_div_of_nonneg_left hm hp (by linarith)
    _ = _ := hratio
    _ ≤ _ := exp_relief (by positivity)

/-- No Taylor remainder or exit-time tail is needed. -/
theorem finite_gain {s a k e η u D P M Z L : ℝ}
    (hs : 0 < s) (hk : 0 < k) (hη : 0 < η) (hD : 0 < D)
    (cap : η*P ≤ D) (varianceBound : u^2*D ≤ Z)
    (moment : k/(1+k)*Z - (k*e)^2*P ≤ M)
    (loss : M/(2*s+(k*e)^2) - a*Real.exp (a*η)*D ≤ 1-L)
    (choice : a*Real.exp (a*η)*(2*s+(k*e)^2) + (k*e)^2/η < k/(1+k)*u^2) :
    L < 1 := by
  have hc := mul_lt_mul_of_pos_right choice hD
  have hv := mul_le_mul_of_nonneg_left varianceBound
    (show 0 ≤ k/(1+k) by positivity)
  have hp := mul_le_mul_of_nonneg_left cap (show 0 ≤ (k*e)^2/η by positivity)
  have he : (k*e)^2/η*(η*P) = (k*e)^2*P := by field_simp
  rw [he] at hp
  have hm : a*Real.exp (a*η)*D < M/(2*s+(k*e)^2) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*s+(k*e)^2)).mpr
    linarith
  linarith

/-- Integrate the capped exit inequality, eliminating the linear term
with the sampled martingale mean. -/
theorem exit_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {y C : Ω → ℝ} {k e : ℝ} (hk : 0 < k) (he : 0 < e)
    (iy : Integrable y μ) (ic : Integrable C μ)
    (iz : Integrable (fun ω => (y ω)^2) μ)
    (im : Integrable (fun ω => (max (y ω) 0)^2) μ)
    (mean : (∫ ω, y ω ∂μ) = 0)
    (path : ∀ᵐ ω ∂μ, -e ≤ y ω ∧ y ω ≤ k*e ∧
      (C ω = 1 ∨ (C ω = 0 ∧ (y ω = -e ∨ y ω = k*e)))) :
    k/(1+k)*(∫ ω, (y ω)^2 ∂μ) - (k*e)^2*(∫ ω, C ω ∂μ) ≤
      ∫ ω, (max (y ω) 0)^2 ∂μ := by
  have hl : Integrable (fun ω => k/(1+k)*((y ω)^2 + e*y ω)) μ :=
    (iz.add (iy.const_mul e)).const_mul (k/(1+k))
  have hr := ic.const_mul ((k*e)^2)
  have h :
      (∫ ω, k/(1+k)*((y ω)^2+e*y ω) - (k*e)^2*C ω ∂μ) ≤
      ∫ ω, (max (y ω) 0)^2 ∂μ := by
    apply integral_mono_ae (hl.sub hr) im
    filter_upwards [path] with ω hω
    exact exit_point hk he hω.1 hω.2.1 hω.2.2
  rw [integral_sub hl hr,integral_const_mul,integral_const_mul,
    integral_add iz (iy.const_mul e),integral_const_mul,mean,mul_zero,add_zero] at h
  exact h

/-- If the rule reaches the boundary before its cap, increments after
that first contact account for the entire terminal positive part. -/
theorem hit_point {z y d : ℝ}
    (hit : z = d ∨ (y = z ∧ y ≤ d)) :
    (max (y-d) 0)^2 ≤ (y-z)^2 := by
  rcases hit with h | ⟨h,h'⟩
  · rw [h]
    rcases le_total (y-d) 0 with h1 | h1
    · rw [max_eq_right h1,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left h1]
  · rw [max_eq_right (sub_nonpos.mpr h'), h, sub_self]

theorem sampled_variance {Y Z C U V : ℝ} (cross : C = Z)
    (late : Y = V) (early : Z = U) :
    Y-2*C+Z = V-U := by linarith

/-- The rule index ranges over all admissible bounded continuations.
Only rule-level estimates are assumed. No maximizing rule is needed. -/
theorem stop_from_rules {ι : Type*} {f : ι → ℝ} {value g s S T d a : ℝ}
    (hS : 0 < S) (hT : 0 ≤ T) (hd : 0 < d) (hg : g < 0)
    (hfar : s^4*T ≤ 2*a*S*d^2)
    (lub : IsLUB (range f) value) (now : g ≤ value)
    (rules : ∀ i, ∃ P M E L : ℝ, 0 ≤ E ∧ P*d^2 ≤ s^2*E ∧ M ≤ s^2*T*P ∧
      1 + a*E - M/(2*S) ≤ L ∧ f i = g*L) : value = g := by
  apply terminal_stop f value g lub now
  intro i
  obtain ⟨P,M,E,L,he,hp,hm,ht,eq⟩ := rules i
  rw [eq]
  exact loss_to_stop hg (stop_far hS hT hd he hp hm ht hfar)

end IA
''',
'IA/Model.lean': r'''import Mathlib

/-! Gaussian updating, the conditional investment objective and the two caps. -/
noncomputable section
namespace IA

def variance (s q : ℝ) : ℝ := s / (1 + s*q)

theorem variance_pos {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    0 < variance s q := by
  unfold variance
  positivity

theorem variance_split {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    s - variance s q = s^2*q/(1+s*q) := by
  have h : 0 < 1 + s*q := by positivity
  unfold variance
  field_simp
  all_goals ring

theorem precision {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) :
    1 / variance s q = 1/s + q := by
  have h : 0 < 1 + s*q := by positivity
  unfold variance
  field_simp


theorem update {s q t : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    variance (variance s q) t = variance s (q+t) := by
  have h : 0 < 1 + s*q := by positivity
  have k : 0 < 1 + s*(q+t) := by positivity
  have l : 0 < 1 + s/(1+s*q)*t := by positivity
  unfold variance
  field_simp
  all_goals ring

theorem linear_filter {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (x z : ℝ) :
    x + variance s q * (z-x*q) = variance s q * (x/s+z) := by
  have h : 0 < 1 + s*q := by positivity
  unfold variance
  field_simp
  all_goals ring

theorem predictive {s p b σ : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hσ : 0 < σ) :
    variance s (b^2*p/σ^2) = σ^2*s/(σ^2+b^2*s*p) := by
  have h : 0 < σ^2+b^2*s*p := by positivity
  have k : 0 < 1+s*(b^2*p/σ^2) := by positivity
  unfold variance
  field_simp


theorem gaussian_square {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (y m : ℝ) :
    (y-m)^2/v + y^2/s =
      m^2/(s+v) + (y-m*s/(s+v))^2/(s*v/(s+v)) := by
  have h : 0 < s+v := by positivity
  field_simp
  all_goals ring

/-- m is posterior excess mean, a = γ s. -/
def ce (m a w : ℝ) : ℝ := m*w - a*w^2/2

def holding (m a : ℝ) : ℝ := max (m/a) 0

theorem ce_gap {a : ℝ} (ha : 0 < a) (m w : ℝ) :
    ce m a (m/a) - ce m a w = a*(w-m/a)^2/2 := by
  unfold ce
  field_simp
  all_goals ring

theorem holding_unique {m a w : ℝ} (ha : 0 < a) (hw : 0 ≤ w)
    (hne : w ≠ holding m a) : ce m a w < ce m a (holding m a) := by
  unfold holding at hne ⊢
  rcases le_total 0 (m/a) with h | h
  · rw [max_eq_left h] at hne ⊢
    have hp := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith [ce_gap ha m w]
  · rw [max_eq_right h] at hne ⊢
    have hm : m ≤ 0 := by simpa using (div_le_iff₀ ha).mp h
    have hp := mul_pos ha (sq_pos_of_ne_zero hne)
    unfold ce
    linarith [mul_nonpos_of_nonpos_of_nonneg hm hw]

theorem conditional_optimum {m γ s w : ℝ} (hγ : 0 < γ) (hs : 0 < s)
    (hw : 0 ≤ w) (hne : w ≠ holding m (γ*s)) (K : ℝ) :
    -Real.exp (-γ*(K + ce m (γ*s) w)) <
    -Real.exp (-γ*(K + ce m (γ*s) (holding m (γ*s)))) := by
  apply neg_lt_neg
  apply Real.exp_lt_exp.mpr
  apply mul_lt_mul_of_neg_left _ (neg_lt_zero.mpr hγ)
  linarith [holding_unique (mul_pos hγ hs) hw hne]

theorem optimal_exponent {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) (m : ℝ) :
    γ * ce m (γ*s) (holding m (γ*s)) = (max m 0)^2/(2*s) := by
  unfold holding ce
  rcases le_total 0 m with h | h
  · rw [max_eq_left h, max_eq_left (div_nonneg h (mul_pos hγ hs).le)]
    field_simp
    all_goals ring
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h (mul_pos hγ hs).le)]
    ring

theorem binary_threshold {W : ℝ} (hW : 0 < W) (m a : ℝ) :
    0 < ce m a W ↔ a*W/2 < m := by
  unfold ce
  constructor
  · intro h
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right hn hW.le]
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h hW]

theorem capped_hinges {a W : ℝ} (ha : 0 < a) (hW : 0 ≤ W) (m : ℝ) :
    min W (holding m a) = (max m 0 - max (m-a*W) 0)/a := by
  unfold holding
  have h := mul_nonneg ha.le hW
  rcases le_total m 0 with hm | hm
  · have hma := div_nonpos_of_nonpos_of_nonneg hm ha.le
    rw [max_eq_right hma, min_eq_right hW, max_eq_right hm,
      max_eq_right (show m-a*W ≤ 0 by linarith)]
    simp
  · rw [max_eq_left hm, max_eq_left (div_nonneg hm ha.le)]
    rcases le_total m (a*W) with hl | hl
    · rw [min_eq_right ((div_le_iff₀ ha).mpr (by linarith)),
        max_eq_right (sub_nonpos.mpr hl), sub_zero]
    · rw [min_eq_left ((le_div_iff₀ ha).mpr (by linarith)),
        max_eq_left (sub_nonneg.mpr hl)]
      field_simp
      all_goals ring

theorem delay {ρ : ℝ} (hρ : 0 < ρ) (c d t : ℝ) :
    c*(ρ*t)+d*t = (c+d/ρ)*(ρ*t) := by
  field_simp


end IA
''',
'IA/Static.lean': r'''import IA.Model

/-! Static choice. H and J denote the two factors in OA.5.
Analytic inputs are explicit in each theorem. -/
noncomputable section
open Set Filter Topology
namespace IA

def gain (K D H₀ H : ℝ) : ℝ := Real.exp (-K) * (H₀ - Real.exp D * H)

theorem gain_formula (K D H₀ H : ℝ) :
    -Real.exp (D-K)*H - (-Real.exp (-K)*H₀) = gain K D H₀ H := by
  rw [sub_eq_add_neg D K, Real.exp_add]
  unfold gain
  ring

theorem gain_positive (K D H₀ H : ℝ) :
    0 < gain K D H₀ H ↔ Real.exp D * H < H₀ := by
  unfold gain
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).trans sub_pos

theorem fixed_jump {D H : ℝ} (K : ℝ) (hD : 0 < D) (hH : 0 < H) :
    gain K D H H < 0 := by
  have h := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hD) hH
  rw [Real.exp_zero, one_mul] at h
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr h)

theorem no_jump (K H : ℝ) : gain K 0 H H = 0 := by
  simp [gain]

theorem rank_scale (a x y : ℝ) :
    Real.exp a * x ≤ Real.exp a * y ↔ x ≤ y := by
    constructor
    · intro h
      by_contra! hn
      exact (mul_lt_mul_of_pos_left hn (Real.exp_pos a)).not_ge h
    · exact fun h => mul_le_mul_of_nonneg_left h (Real.exp_pos a).le

theorem full_info {D P H : ℝ} (K : ℝ) (hP : 0 < P) (hH : 0 < H) :
    0 < gain K D H P ↔ D < Real.log H - Real.log P := by
  rw [gain_positive, ← Real.log_lt_log_iff (mul_pos (Real.exp_pos D) hP) hH,
    Real.log_mul (Real.exp_pos D).ne' hP.ne', Real.log_exp, lt_sub_iff_add_lt]

theorem risk_derivative (R κ C γ H₀ H : ℝ) :
    HasDerivAt (fun u => gain (u*R*κ) (u*R*C) H₀ H)
      (-R*κ*gain (γ*R*κ) (γ*R*C) H₀ H + R*C*(-Real.exp (γ*R*C-γ*R*κ)*H)) γ := by
  have hK := (((hasDerivAt_id γ).mul_const R).mul_const κ).neg.exp
  have hC := ((((hasDerivAt_id γ).mul_const R).mul_const C).exp.mul_const H).const_sub H₀
  unfold gain
  convert hK.mul hC using 1
  simp only [Pi.neg_apply, id_eq]
  rw [sub_eq_add_neg (γ*R*C) (γ*R*κ), Real.exp_add]
  ring

theorem risk_sign {R κ cost v u : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    (hc : 0 < cost) (hv : 0 < v) (hu : u < 0) :
    -R*κ*v + R*cost*u < 0 := by
  have h := mul_nonneg (mul_nonneg hR.le hκ) hv.le
  linarith [mul_neg_of_pos_of_neg (mul_pos hR hc) hu]

theorem marginal {q s J H L D K : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f (-s*J/2) q) (he : f q = H) :
    HasDerivAt (fun x => -Real.exp (D + L*(x-q))*f x + K)
      (Real.exp D * (s*J/2 - L*H)) q := by
  have hd : HasDerivAt (fun x : ℝ => D + L*(x-q)) L q := by
    simpa using (((hasDerivAt_id q).sub_const q).const_mul L).const_add D
  convert ((hd.exp.neg.mul hf).add_const K) using 1
  simp only [Pi.neg_apply, he, sub_self, mul_zero, add_zero]
  ring

theorem marginal_at_equal (s L : ℝ) :
    s*(1/2) / 2 - L*1 = (s-4*L)/4 := by ring

theorem zero_cost_strict {s J : ℝ} (D H : ℝ) (hs : 0 < s) (hj : 0 < J) :
    0 < Real.exp D * (s*J/2 - 0*H) := by
  rw [zero_mul, sub_zero]
  positivity

theorem curvature {s H J L L' H'' : ℝ}
    (hs : 0 < s) (hj : 0 < J) (hjh : J ≤ H) (hl : 0 ≤ L')
    (h2 : 3*s^2*J/4 ≤ H'') :
    0 < H'' + 2*L*(-s*J/2) + (L^2 + L')*H := by
  have hp : 0 < J*((L-s/2)^2+s^2/2) := by positivity
  have h1 := mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hjh)
  have h3 := mul_nonneg hl (hj.le.trans hjh)
  linarith

theorem j_to_curvature {s J J' : ℝ} (hs : 0 < s) (h : J' ≤ -s*J/2) :
    3*s^2*J/4 ≤ s^2*J/2-s*J'/2 := by
  linarith [mul_le_mul_of_nonneg_left h hs.le]

theorem gross_ce_bound {E H H₀ b : ℝ} (hE : 0 < E) (h₀ : 0 < H₀)
    (lower : b*H₀ ≤ H) (active : E*H < H₀) : E*b < 1 := by
  by_contra! hn
  linarith [mul_le_mul_of_nonneg_left lower hE.le, mul_le_mul_of_nonneg_right hn h₀.le]

theorem static_exists (v : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hu : UpperSemicontinuousOn v (Icc 0 B))
    (ht : ∀ x, B < x → v x ≤ v 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ B ∧ ∀ x, 0 ≤ x → v x ≤ v q := by
  obtain ⟨q,hq,h⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (nonempty_Icc.mpr hB) isCompact_Icc hu
  refine ⟨q,hq.1,hq.2,?_⟩
  intro x hx
  rcases le_or_gt x B with hb | hb
  · exact h ⟨hx,hb⟩
  · exact (ht x hb).trans (h ⟨le_rfl,hB⟩)

theorem lumpy {v : ℝ → ℝ} {q ε : ℝ} (hq : 0 < q)
    (hsmall : ∀ x, 0 < x → x < ε → v x < v 0)
    (opt : v 0 ≤ v q) : ε ≤ q := by
  exact le_of_not_gt (fun h => (hsmall q hq h).not_ge opt)

theorem choke {G : ℝ → ℝ} {F c : ℝ}
    (bounded : BddAbove ((fun q => (G q - F)/q) '' Ioi 0)) :
    c < sSup ((fun q => (G q - F)/q) '' Ioi 0) ↔
      ∃ q : ℝ, 0 < q ∧ F+c*q < G q := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply csSup_le
    · have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by norm_num)
      exact ⟨_, (1 : ℝ), h1, rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact (div_le_iff₀ hq).mpr (by linarith [hn q hq])
  · rintro ⟨q,hq,h⟩
    have h' : c < (G q-F)/q := (lt_div_iff₀ hq).mpr (by linarith)
    exact h'.trans_le (le_csSup bounded ⟨q,hq,rfl⟩)

/-- Pairwise revealed preference. K(q) can be q or q². -/
theorem demand {f K : ℝ → ℝ} {a b x y : ℝ} (hab : a < b)
    (hK : StrictMonoOn K (Ici 0)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (low : f y - a*K y ≤ f x - a*K x)
    (high : f x - b*K x ≤ f y - b*K y) : y ≤ x := by
  by_contra! h
  have hp := mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hK hx hy h))
  linarith

theorem strict_demand {d : ℝ → ℝ} {x y : ℝ}
    (hd : StrictAntiOn d (Ioi 0)) (hx : 0 < x) (hy : 0 < y)
    (h : d x < 0) (e : d y = 0) : y < x := by
  by_contra! hn
  have h1 := hd.antitoneOn hx hy hn
  linarith

theorem static_gap {s S H J q Q : ℝ} (hs : 0 < s) (hS : 0 < S)
    (hh : 0 < H) (hj : J < H) (foc : s*J = S*H)
    (clock : Q-q = 1/S-1/s) :
    q < Q ∧ Q-q = (H-J)/(S*H) := by
  have he : Q-q = (H-J)/(S*H) := by
    rw [clock]
    field_simp
    all_goals linarith
  refine ⟨sub_pos.mp ?_, he⟩
  rw [he]
  exact div_pos (sub_pos.mpr hj) (mul_pos hS hh)

end IA
''',
'IA/Stopping.lean': r'''import IA.Model

/-! Deterministic implications of the stopping estimates in OA.5.
All stochastic estimates used as premises are visible in the types. -/
noncomputable section
open Set Filter Topology
namespace IA

def horizon (s a : ℝ) : ℝ := max (1/(2*a) - 1/s) 0

theorem before_horizon {s a q : ℝ} (hs : 0 < s) (ha : 0 < a) (hq : 0 ≤ q) :
    q < horizon s a ↔ 2*a < variance s q := by
  rw [horizon, lt_max_iff, or_iff_left (not_lt.mpr hq), lt_sub_iff_add_lt]
  have hv := variance_pos hs hq
  rw [add_comm, ← precision hs hq]
  rw [div_lt_div_iff₀ hv (by positivity : 0 < 2*a), one_mul, one_mul]

theorem horizon_positive {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    0 < horizon s a ↔ 2*a < s := by
  simpa [variance] using before_horizon hs ha (le_refl (0 : ℝ))

/-- Algebra after dividing g_q and g_xx by the negative exercise utility. -/
theorem active_generator {s : ℝ} (hs : 0 < s) (y a : ℝ) :
    y^2/2 - a + s^2/2*(1/s - y^2/s^2) = s/2-a := by
  field_simp
  all_goals ring

theorem positive_exit_gain {s a k : ℝ} (h : 2*a < s) (hk : 0 < k)
    (hchoice : 2*a/(s-2*a) < k) : 0 < s*k/(2*(k+1))-a := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by positivity : 0 < 2*(k+1))).mpr
  linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hchoice]

theorem strict_continuation {V g coeff : ℝ} {r : ℝ → ℝ}
    (hp : 0 < coeff)
    (small : Tendsto (fun e => r e/e^2) (𝓝[>] 0) (𝓝 0))
    (feasible : ∀ᶠ e in 𝓝[>] (0 : ℝ), g + coeff*e^2 + r e ≤ V) :
    g < V := by
  have hb := small.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hp))
  have hE : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨e,he,hr,hv⟩ := (hE.and (hb.and feasible)).exists
  have hpos : 0 < e := he
  have hl : -coeff < r e/e^2 := hr
  linarith [(lt_div_iff₀ (pow_pos hpos 2)).mp hl]

/-- First inequality is the stopped martingale bound after clearing d².
The second is the occupation estimate. The last is the exponential tangent bound. -/
theorem stop_far {s S T d a P M E L : ℝ} (hs : 0 < S) (ht : 0 ≤ T)
    (hd : 0 < d) (he : 0 ≤ E)
    (hit : P*d^2 ≤ s^2*E)
    (moment : M ≤ s^2*T*P)
    (tangent : 1 + a*E - M/(2*S) ≤ L)
    (far : s^4*T ≤ 2*a*S*d^2) : 1 ≤ L := by
  have h1 := mul_le_mul_of_nonneg_left hit (mul_nonneg (sq_nonneg s) ht)
  have h2 := mul_le_mul_of_nonneg_right moment (sq_nonneg d)
  have h3 := mul_le_mul_of_nonneg_right far he
  have h4 : M ≤ a*E*(2*S) := by
    by_contra! hbad
    have hstrict := mul_lt_mul_of_pos_right hbad (pow_pos hd 2)
    linarith
  linarith [(div_le_iff₀ (by positivity : 0 < 2*S)).mpr h4]

/-- The same ratio estimate applies to the tilted upper bound for a cap. -/
theorem loss_to_stop {g L : ℝ} (hg : g < 0) (h : 1 ≤ L) : g*L ≤ g := by
  simpa using mul_le_mul_of_nonpos_left h hg.le

/-- Extract the unique lower exercise ray from the value function,
including strict separation of the boundary from the investment threshold. -/
theorem lower_region {h g : ℝ → ℝ} {R L : ℝ} (hL : L ≤ R)
    (hc : Continuous h) (hm : Monotone h) (major : ∀ x, g x ≤ h x)
    (flat : ∀ x, x ≤ R → g x = g R) (stop : h L = g L)
    (cont : ∀ x, R ≤ x → g x < h x) :
    ∃ b, L ≤ b ∧ b < R ∧ (∀ x, h x = g x ↔ x ≤ b) ∧
      (∀ x, b < x → g x < h x) := by
  let S := Icc L R ∩ {x | h x = g R}
  have hclosed : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hmem : L ∈ S := ⟨⟨le_rfl,hL⟩,stop.trans (flat L hL)⟩
  have hid : ContinuousOn (fun x : ℝ => x) S := continuous_id.continuousOn
  obtain ⟨b,hb,hmx⟩ := hclosed.exists_isMaxOn ⟨L,hmem⟩ hid
  have hbR : b ≤ R := hb.1.2
  have hbe : h b = g R := hb.2
  have hbr : b < R := by
    apply lt_of_le_of_ne hbR
    intro he
    rw [he] at hbe
    exact (cont R le_rfl).ne hbe.symm
  have iff_stop (x : ℝ) : h x = g x ↔ x ≤ b := by
    constructor
    · intro he
      by_cases hxl : x ≤ L
      · exact hxl.trans hb.1.1
      have hxr : x ≤ R := le_of_not_gt (fun hr => (cont x hr.le).ne he.symm)
      have hxS : x ∈ S := ⟨⟨(lt_of_not_ge hxl).le,hxr⟩,he.trans (flat x hxr)⟩
      exact hmx hxS
    · intro hx
      apply le_antisymm _ (major x)
      rw [flat x (hx.trans hbR), ← hbe]
      exact hm hx
  refine ⟨b,hb.1.1,hbr,iff_stop,?_⟩
  intro x hx
  exact lt_of_le_of_ne (major x) (fun he => hx.not_ge ((iff_stop x).mp he.symm))

theorem payoff_order {b u v : ℝ} (hb : b ≤ 0) (hv : u ≤ v) :
    Real.exp v * b ≤ Real.exp u * b :=
  mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr hv) hb

theorem cost_order {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) (y : ℝ) (hy : y ≤ 0) :
    Real.exp (b*t)*y ≤ Real.exp (a*t)*y :=
  payoff_order hy (mul_le_mul_of_nonneg_right hab ht)

theorem quadratic_extra {t q : ℝ} (hq : 0 ≤ q) (ht : q ≤ t) :
    0 ≤ t^2-q^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (hq.trans ht) hq)]

theorem value_order {ι : Type*} {f g : ι → ℝ} {v w : ℝ}
    (hf : IsLUB (range f) v) (hg : IsLUB (range g) w)
    (h : ∀ i, f i ≤ g i) : v ≤ w := by
  apply hf.2
  rintro _ ⟨i,rfl⟩
  exact (h i).trans (hg.1 ⟨i,rfl⟩)

theorem stop_inclusion {ι : Type*} {f g : ι → ℝ} {v w z : ℝ}
    (hf : IsLUB (range f) v) (hg : IsLUB (range g) w)
    (h : ∀ i, f i ≤ g i) (now : z ≤ v) (old : w = z) : v = z :=
  le_antisymm ((value_order hf hg h).trans_eq old) now

theorem earlier_stop {S T : Set ℝ} {x y : ℝ} (h : S ⊆ T)
    (hx : IsLeast S x) (hy : IsLeast T y) : y ≤ x := hy.2 (h hx.1)

end IA
''',
'IA/TerminalTail.lean': r'''import IA.Comparison

/-! Theorem 5(ii) via the conditional terminal tail.
This proof needs a Gaussian transition at the stopping time, not a formula
for the probability of ever crossing the threshold. -/
noncomputable section
open MeasureTheory Set
namespace IA

theorem early_tail_point {Q t p : ℝ}
    (hQ : 0 ≤ Q) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (early : t < Q → 1/2 ≤ p) :
    Q - 2*Q*p ≤ t := by
  rcases lt_or_ge t Q with h | h
  · linarith [mul_le_mul_of_nonneg_left (early h) hQ]
  · linarith [mul_nonneg hQ hp]

theorem normal_half {Φ : ℝ → ℝ} {R x u : ℝ}
    (mono : Monotone Φ) (median : Φ 0 = 1/2) (hx : x ≤ R) (hu : 0 ≤ u) :
    1/2 ≤ Φ ((R-x)/u) := by
  rw [← median]
  exact mono (div_nonneg (sub_nonneg.mpr hx) hu)

section
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- f is the indicator of an adverse terminal belief. m is the stopped sigma algebra.
The integration step uses Mathlib's conditional expectation theorem. -/
theorem terminal_lower {Q : ℝ} {τ f : Ω → ℝ} {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (hQ : 0 ≤ Q) (hi : Integrable τ μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ μ[f | m] ω)
    (half : ∀ᵐ ω ∂μ, τ ω < Q → 1/2 ≤ μ[f | m] ω) :
    Q - 2*Q*(∫ ω, f ω ∂μ) ≤ ∫ ω, τ ω ∂μ := by
  have ip : Integrable (μ[f | m]) μ := integrable_condExp
  have he : (∫ ω, Q - 2*Q*μ[f | m] ω ∂μ) ≤ ∫ ω, τ ω ∂μ := by
    apply integral_mono_ae ((integrable_const Q).sub (ip.const_mul (2*Q))) hi
    filter_upwards [hn,hp,half] with ω h1 h2 h3
    exact early_tail_point hQ h1 h2 h3
  rw [integral_sub (integrable_const Q) (ip.const_mul (2*Q)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_condExp hm] at he
  exact he

/-- q is the static optimizer. The Gaussian conditional law and contact property
are used only in the positive-entry branch. u is the remaining standard deviation. -/
theorem comparison_from_terminal {Q q p R : ℝ} {τ X u f : Ω → ℝ}
    {m : MeasurableSpace Ω} {Φ d : ℝ → ℝ}
    (hm : m ≤ m₀) (hQ : 0 ≤ Q) (hq : 0 ≤ q)
    (hi : Integrable τ μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ τ ω)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ μ[f | m] ω)
    (law : ∀ᵐ ω ∂μ, τ ω < Q →
      μ[f | m] ω = Φ ((R-X ω)/u ω) ∧ 0 < u ω)
    (mono : Monotone Φ) (median : Φ 0 = 1/2)
    (tail : (∫ ω, f ω ∂μ) = 1-p)
    (contact : 0 < q → ∀ᵐ ω ∂μ, τ ω < Q → X ω ≤ R)
    (hd : StrictAntiOn d (Ioi 0)) (foc : 0 < q → d q = 0)
    (hb : 0 < Q*(2*p-1)) (sign : d (Q*(2*p-1)) ≤ 0) :
    q ≤ ∫ ω, τ ω ∂μ := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]
    exact integral_nonneg_of_ae hn
  · have half : ∀ᵐ ω ∂μ, τ ω < Q → 1/2 ≤ μ[f | m] ω := by
      filter_upwards [law,contact h] with ω hl hc
      intro he
      obtain ⟨hval,hu⟩ := hl he
      rw [hval]
      exact normal_half mono median (hc he) hu.le
    have hbound := terminal_lower (Ω := Ω) (m₀ := m₀) (μ := μ) (m := m)
      (τ := τ) (f := f) (Q := Q) hm hQ hi hn hp half
    rw [tail] at hbound
    linarith [static_cut hd h hb (foc h) sign]

end
end IA
''',
'lake-manifest.json': r'''{"version": "1.1.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"url": "https://github.com/leanprover-community/mathlib4.git",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "8a178386ffc0f5fef0b77738bb5449d50efeea95",
   "name": "mathlib",
   "manifestFile": "lake-manifest.json",
   "inputRev": "8a178386ffc0f5fef0b77738bb5449d50efeea95",
   "inherited": false,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/plausible",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "83e90935a17ca19ebe4b7893c7f7066e266f50d3",
   "name": "plausible",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/LeanSearchClient",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "c5d5b8fe6e5158def25cd28eb94e4141ad97c843",
   "name": "LeanSearchClient",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/import-graph",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "48d5698bc464786347c1b0d859b18f938420f060",
   "name": "importGraph",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/ProofWidgets4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "3c52dee17f0cd89c1ec14de78920d1bdaa3d26b3",
   "name": "proofwidgets",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v0.0.95",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/aesop",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "7152850e7b216a0d409701617721b6e469d34bf6",
   "name": "aesop",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/quote4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "707efb56d0696634e9e965523a1bbe9ac6ce141d",
   "name": "Qq",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/batteries",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "756e3321fd3b02a85ffda19fef789916223e578c",
   "name": "batteries",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover/lean4-cli",
   "type": "git",
   "subDir": null,
   "scope": "leanprover",
   "rev": "7802da01beb530bf051ab657443f9cd9bc3e1a29",
   "name": "Cli",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.29.0",
   "inherited": true,
   "configFile": "lakefile.toml"}],
 "name": "«information-acquisition»",
 "lakeDir": ".lake"}
''',
'lakefile.toml': r'''name = "information-acquisition"
version = "0.15.0"
defaultTargets = ["IA"]

[leanOptions]
autoImplicit = false
warningAsError = true

[[lean_lib]]
name = "IA"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "8a178386ffc0f5fef0b77738bb5449d50efeea95"
''',
'lean-toolchain': r'''leanprover/lean4:v4.29.0
''',
'scripts/check': r'''#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if (( $# > 1 )); then
  echo "Usage: scripts/check [--fetch-cache]" >&2
  exit 2
fi

case "${1:-}" in
  --fetch-cache)
    lake exe cache get
    ;;
  "") ;;
  *) echo "Usage: scripts/check [--fetch-cache]" >&2; exit 2 ;;
esac

lake build
lake env lean Audit.lean
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" lake env leanchecker --verbose IA
''',
}
check_lean_project(source)
