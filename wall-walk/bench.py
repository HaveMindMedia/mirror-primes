"""Race the wall walk against primesieve: same tops, same threads, alternating runs, exact counts checked.
Build first: clang -O3 -mcpu=native -o wall-walk wall-walk.c -lpthread   (primesieve: brew install primesieve)
Run: python3 bench.py [threads]"""
import subprocess, sys, time, os
T = sys.argv[1] if len(sys.argv) > 1 else str(os.cpu_count())
KNOWN = {"1e10": "455052511", "1e11": "4118054813", "1e12": "37607912018"}
if "--1e13" in sys.argv: KNOWN["1e13"] = "346065536839"  # about 2 min per run per tool on an M4
T = next((a for a in sys.argv[1:] if not a.startswith("--")), T)
for N, want in KNOWN.items():
    times = {"wall walk": [], "primesieve": []}
    for _ in range(3):
        for k, c in (("wall walk", ["./wall-walk", N, T]), ("primesieve", ["primesieve", N, "-c", "-q", "-t" + T])):
            t = time.time(); out = subprocess.run(c, capture_output=True, text=True).stdout; dt = time.time() - t
            assert want in out, f"{k} count wrong at {N}"
            times[k].append(dt)
    print(N, " ".join(f"{k} {min(v):.2f}s (best of 3)" for k, v in times.items()), "| counts exact")
