"""Measure direct MM0 and explicit checking on the same authenticated input."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from counters import build_counters

HERE = Path(__file__).resolve().parent
COMPILER = HERE.parent
ROOT = COMPILER.parent
REFERENCE = ROOT / "docs/direct-r-handoff/verification/mm0-compiler/linear-release-8-preflight-2026-12-14.json"
WORKER = HERE / "stages.mjs"
DIRECT_FIELDS = ("prefixEnd", "packets", "allProofOps", "theoremProofOps", "theoremProofBytes",
                 "defHeaders", "defHeaderU", "calls", "callU", "endChecks", "endU", "unfolds", "unfoldU")
LIMITS = ("MM0_MAX_INPUT_BYTES", "MM0_MAX_OUTPUT_BYTES", "MM0_MAX_PARSE_DEPTH",
          "MM0_VERIFY_TIMEOUT_MS", "PTSRK_CHECK_MEMORY_MIB")
SHORT = [1, 8, 32, 128, 512, 2048]
SHIFT = [(k,k) for k in (8,16,32,64,128)]
WIDE = [(k,16) for k in (4,16,64,128)] + [(64,1),(64,64)]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_table(path, records):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, list(records[0]), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(records)


def measured(args, env, stdin=None):
    """wait4 on this pid. Every component measurement is a fresh, childless process."""
    argv = [os.fspath(a) for a in args]
    exe = shutil.which(argv[0])
    if not exe:
        raise FileNotFoundError(argv[0])
    with open(stdin or os.devnull, "rb") as source, tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        actions = [(os.POSIX_SPAWN_DUP2, f.fileno(), n) for n,f in enumerate((source,out,err))]
        start = time.perf_counter_ns()
        pid = os.posix_spawn(exe, argv, env, file_actions=actions)
        _, status, usage = os.wait4(pid, 0)
        wall = time.perf_counter_ns() - start
        out.seek(0)
        err.seek(0)
        stdout = out.read()
        if status != 0:
            raise RuntimeError(f"{argv} exited {os.waitstatus_to_exitcode(status)}\n{err.read().decode(errors='replace')}")
    rss = usage.ru_maxrss * (1024 if sys.platform.startswith("linux") else 1)
    if rss <= 0:
        raise RuntimeError("wait4 supplied no peak resident memory")
    return stdout, {"wall_ns":wall, "user_us":round(usage.ru_utime*1e6),
                    "system_us":round(usage.ru_stime*1e6), "rss_bytes":rss}


def direct_counts(counted, mmb, spec, names):
    output = subprocess.check_output([counted,mmb], input=spec.read_bytes(), text=False).decode().splitlines()
    assert len(output) == len(names)+1
    counts = {}
    for key,line in zip([*names,"*"],output,strict=True):
        tag,*values = line.split()
        assert tag == ("whole" if key=="*" else "public")
        counts[key] = dict(zip(DIRECT_FIELDS, map(int,values), strict=True))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="parent of a fresh measurement directory")
    parser.add_argument("--mm0", type=Path, default=os.environ.get("MM0_SOURCE"), help="pinned MM0 checkout")
    parser.add_argument("--trials", type=int, default=3, help="fresh processes per measurement (default 3)")
    parser.add_argument("--quick", action="store_true", help="tutorial and the smallest case from each scaling family")
    args = parser.parse_args()
    if not args.mm0 or args.trials < 1:
        parser.error("Supply --mm0 or MM0_SOURCE, and at least one trial")
    if sys.platform != "darwin" and not sys.platform.startswith("linux"):
        parser.error("Peak RSS units are implemented for macOS and Linux")
    mm0 = args.mm0.resolve()
    args.output.mkdir(parents=True,exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="checking-cost-",dir=args.output.resolve()))
    print("Measurements:",work,flush=True)
    env = {k:v for k,v in os.environ.items() if k not in LIMITS}
    verifier = env.get("MM0C","mm0-c")
    mm0rs = env.get("MM0RS","mm0-rs")
    java = str(Path(env["JAVA_HOME"])/"bin/java") if env.get("JAVA_HOME") else "java"
    jar = Path(env.get("EXPLICIT_CHECKER_JAR",ROOT/"explicit/_build/kernels/kernels.jar")).resolve(strict=True)
    stock = {"wasm":["node","--wasm-max-mem-pages=1024",ROOT/"explicit/tools/run.mjs","check"],
             "jvm":[java,"-Xmx64m","-jar",jar,"check"]}
    counted, wasm_counter = build_counters(mm0, ROOT/"explicit/checker.wat", work)
    fixture = COMPILER/"fixtures/projections.mmb"
    different = (COMPILER/"fixtures/projections.mm0").read_bytes()+b"\nsort compilerProbe;\n"
    for binary in (verifier,counted):
        reject = subprocess.run([binary,fixture], input=different, capture_output=True)
        if reject.returncode != 255 or b"expecting a sort" not in reject.stderr:
            raise RuntimeError(f"Expected a specification-aware MM0 verifier at {binary}")
    reference = json.loads(REFERENCE.read_text())
    datasets = []
    for group,desc in reference["corpora"].items():
        if args.quick and group != "tutorial":
            continue
        spec,script = mm0/desc["spec"], mm0/desc["proof_source"]
        assert sha(spec)==desc["spec_sha256"] and sha(script)==desc["mm1_sha256"]
        mmb = work/(group+".mmb")
        subprocess.run([mm0rs,"compile","--strip","-W",script,mmb],check=True)
        assert sha(mmb)==desc["stripped_mmb"]["sha256"]
        names = re.findall(r"^\s*theorem\s+([A-Za-z_]\w*)", re.sub(r"--[^\n]*","",spec.read_text()),re.M)
        golden = {r[1]:r for r in reference["rows"] if r[0]==group}
        assert names==list(golden) and len(names)==desc["public_theorems"]
        datasets.append((group,spec,mmb,golden,None))
    for family,params in [("short",[(1,n) for n in SHORT]),("shift",SHIFT),("wide",WIDE)]:
        for width,repeats in params[:1] if args.quick else params:
            group = f"{family}-{width}x{repeats}"
            path = work/group
            path.mkdir()
            subprocess.run(["node",WORKER,"fixture",path,family,str(width),str(repeats)],check=True,env=env)
            datasets.append((group,path/"public.mm0",path/"proof.mmb",{"result":None},(family,width,repeats)))

    samples, cases, files = [], [], {}
    pin, cert = work/"current.pin", work/"current.xpr"
    accepted = b"accepted"
    for group,spec,mmb,golden,family in datasets:
        counts = direct_counts(counted,mmb,spec,golden)
        data = {"spec_sha256":sha(spec),"mmb_sha256":sha(mmb),"mm0_bytes":spec.stat().st_size,
                "mmb_bytes":mmb.stat().st_size,"whole":counts["*"]}
        files[group] = data
        def stage(name,label,argv,trial,stdin=None,detail=False,backend_env=env):
            stdout,sample = measured(argv,backend_env,stdin)
            spans = json.loads(stdout) if detail else {}
            samples.append({"source":group,"theorem":name,"stage":label,"trial":trial,**sample,
                            "phase_ns":json.dumps(spans,separators=(",",":"))})
            return stdout

        for trial in range(1,args.trials+1):
            stage("*","direct",[verifier,mmb],trial,spec)
        direct_samples = samples[-args.trials:]
        for name,expected in golden.items():
            shared = [spec,mmb,name,pin]
            stage(name,"pin",["node",WORKER,"pin",*shared],1,detail=True)
            if expected:
                assert pin.stat().st_size==expected[6] and sha(pin)==expected[7], (group,name,"pin")
            first_sample = len(samples)
            for trial in range(1,args.trials+1):
                stage(name,"producer",["node",WORKER,"producer",*shared,cert],trial,detail=True)
                actual = sha(cert)
                if trial==1:
                    digest = actual
                assert actual==digest and (not expected or actual==expected[5]), (group,name,"certificate")
                stage(name,"recipient",["node",WORKER,"recipient",spec,name,pin,cert],trial,detail=True)
                for backend,cmd in stock.items():
                    verdict = stage(name,backend,cmd,trial,cert)
                    if backend=="wasm":
                        assert verdict.strip()==accepted
            metrics = json.loads(subprocess.check_output(["node",WORKER,"audit",*shared,cert,wasm_counter],env=env))
            direct = counts[name]
            assert direct["packets"]==metrics["packets"] and direct["theoremProofOps"]==metrics["P"]
            assert (direct["calls"],direct["unfolds"])==(metrics["calls"],metrics["unfolds"])
            if expected:
                assert (cert.stat().st_size,metrics["entries"],metrics["finalBytes"])==tuple(expected[2:5])
            if family:
                kind,k,r = family
                if kind=="short":
                    assert (direct["callU"],metrics["callNodes"],metrics["P"])==(3*r,r,2*r+3)
                    assert (metrics["lookups"],metrics["distinctSlots"])==(2*r+2,1)
                else:
                    assert direct["unfoldU"]==metrics["unfoldNodes"]==r*(k+1)
                    assert metrics["M"]==20
            row = {"source":group,"theorem":name,"mm0_bytes":data["mm0_bytes"],"mmb_bytes":data["mmb_bytes"],
                   "pin_bytes":pin.stat().st_size,"xpr_bytes":cert.stat().st_size,**direct,**metrics,
                   "direct_ms":round(statistics.median(s["wall_ns"] for s in direct_samples)/1e6,3),
                   "direct_peak_bytes":max(s["rss_bytes"] for s in direct_samples)}
            for label in ("producer","recipient","wasm","jvm"):
                selected = [s for s in samples[first_sample:] if s["stage"]==label]
                row[label+"_ms"] = round(statistics.median(s["wall_ns"] for s in selected)/1e6,3)
                row[label+"_peak_bytes"] = max(s["rss_bytes"] for s in selected)
            row.update(pin_sha256=sha(pin),xpr_sha256=digest)
            cases.append(row)

            # Exercise the shipped compound commands for the three real endpoints.
            # Their wall times stand alone; rusage for a process with children is
            # platform dependent, so their RSS is excluded from component tables.
            if expected and name==next(reversed(golden)):
                for backend in stock:
                    dest=work/("cli-"+backend+".xpr")
                    stage(name,"cli_compile_"+backend,["node",COMPILER/"compile.mjs",work,spec,mmb,name,dest,
                          backend,"conversion","explicit",pin],1)
                    assert dest.read_bytes()==cert.read_bytes()
                    msg=stage(name,"cli_check_"+backend,["node",COMPILER/"check-certificate.mjs",work,dest,
                              "--public",spec,name,"conversion",pin],1,backend_env={**env,"MM0_EXPLICIT_BACKEND":backend})
                    assert msg.decode().strip()==f"Verified {expected[3]} explicit entries at a {expected[4]}-byte final classifier."
        print(group, len(golden),"theorems measured",flush=True)
    assert len(cases)==(4 if args.quick else 111+len(SHORT)+len(SHIFT)+len(WIDE))
    write_table(work/"cases.tsv",cases)
    write_table(work/"samples.tsv",samples)
    info = {"suite":"quick" if args.quick else "full","trials":args.trials,"revision":reference["mm0_revision"],
            "platform":platform.platform(),"machine":platform.machine(),"python":platform.python_version(),
            "node":subprocess.check_output(["node","--version"],text=True).strip(),
            "cc":subprocess.check_output([env.get("CC","cc"),"--version"],text=True).splitlines()[0],
            "java":subprocess.run([java,"-version"],capture_output=True,text=True,check=True).stderr.splitlines()[0],
            "sha256":{"mm0-c":sha(Path(shutil.which(verifier))),"mm0-rs":sha(Path(shutil.which(mm0rs))),
                      "mm0-count":sha(counted),"stock-wasm":sha(ROOT/"explicit/bin/checker.wasm"),
                      "stock-jvm":sha(jar),"count-wasm":sha(wasm_counter)},
            "files":files}
    (work/"inputs.json").write_text(json.dumps(info,indent=2)+"\n")
    print(len(cases),"named cases and",len(samples),"process measurements passed.",flush=True)


if __name__ == "__main__":
    main()
