"""Reproduce the fingerprint recorded by Investment_Asymmetry_Lean.py without executing it."""
import ast, hashlib, json, pathlib
base = pathlib.Path(__file__).resolve().parents[1]
expected = '7f195a0f8b36532a64512b3705900f06c23aa13b073b97314add91d25448172e'
paths = ['IA.lean', 'Audit.lean', 'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'scripts/check']
paths += ['IA/'+p.name for p in sorted((base/'IA').glob('*.lean'))]
data = {p: (base/p).read_bytes().decode('utf-8') for p in paths}
code = (base/'colab/Investment_Asymmetry_Lean.py').read_text(encoding='utf-8')
notebook = json.loads((base/'colab/Investment_Asymmetry_Lean.ipynb').read_text(encoding='utf-8'))
embedded = ast.literal_eval(next(n.value for n in ast.parse(code).body if isinstance(n, ast.Assign)
                                  and getattr(n.targets[0], 'id', None) == 'source'))
digest = hashlib.sha256(json.dumps(data,sort_keys=True).encode()).hexdigest()
if len(data)!=16 or digest!=expected or data!=embedded or ''.join(notebook['cells'][1]['source'])!=code:
    raise SystemExit('Mismatch between source tree, Colab wrappers or recorded fingerprint.')
print('Matched 16 project inputs and both Colab wrappers.')
print('Project SHA-256 (JSON)', digest)
