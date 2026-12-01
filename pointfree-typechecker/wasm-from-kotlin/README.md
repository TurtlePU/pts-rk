# Hand-compiling the pointfree PTSrk typechecker

This fork pairs each part of a WebAssembly checker with the Literate Kotlin that it implements. Its live representation follows the Kotlin `Spine`, including the rule cursor and matched operands. It accepts the same postfix certificates and produces the same annotated normal forms as the earlier Wasm port. [Paper (PDF)](HandCompile.pdf) · [Literate manuscript](HandCompile.lkt) · [Extracted WAT](pointfree.wat)

The opening example calls `catalogue[11].instantiate(listOf(zero))` to obtain the typed identity at rank zero, then applies it to $𝒰_0$ and $𝒰_7$. The paper traces those same operations through nine input bytes and shows why both implementations return $𝒰_7:𝒰_0$.

## Extract and run

Run these commands here with Python 3.10+, WABT and Node. The WAT extractor requires only the Python standard library. The first command concatenates the 28 target listings in reading order. The module has 382 physical lines and assembles to 2,883 bytes with WABT 1.0.37.

~~~sh
python3 build.py extract /tmp/pointfree-hand
wat2wasm /tmp/pointfree-hand/pointfree.wat -o /tmp/pointfree-hand/pointfree.wasm
wasm-validate /tmp/pointfree-hand/pointfree.wasm
node ../wasm-port/verify.mjs /tmp/pointfree-hand/pointfree.wasm
~~~

Call `prepare(n)`, copy the closed term’s serialized bytes to the returned offset in `memory`, then call `run()`. A nonzero result and `size()` delimit two prefix trees, the subject followed by its inferred type. Copy them from the current `memory.buffer` before the next call. Rejection gives result and size zero. For example, `0d 00 01 00 00 01 07 00 00` returns `00 07 00 00 00`, encoding $𝒰_7:𝒰_0$. [Wire format](../README.md#read-a-certificate)

## Check the translation

Configure the Literate Kotlin extractor and JVM toolchain as for the Kotlin edition, then run the checks from this directory. [Toolchain and pinned extractor](../README.md#extract-build-and-test)

~~~sh
python3 build.py check
bash check.sh
~~~

The first command checks the 25 quotations against their original Kotlin source and compares the concatenated WAT with the distributed file. The second compiles the Kotlin from the manuscript against a fresh build of the kernel. It checks all 281 packed table bytes, runs the printed identity example and compares the original Kotlin reader with Wasm on 5,277 distinct inputs. For each expression it also computes the expected judgement by applying the original Kotlin kernel operations directly. The Wasm regression suite separately compares the fork and its parent on 5,323 inputs. A two-page memory test checks an exact fit and the next larger rank. [Kotlin cases](Compare.kt) · [Wasm comparison](compare.mjs) · [Parent suite](../wasm-port/verify.mjs)

The parent port’s Rocq equation generator also accepts the extracted binary. Given its reference label file `HilbertExamples.v`, the command below writes the 396 subject/type pairs produced by the fork. The load paths for compiling these equations are documented with the reference libraries. [Preparing Rocq](../README.md) · [Reference labels](../Rust-port/README.md#extract-and-run)

~~~sh
node ../wasm-port/catalogue.mjs /tmp/pointfree-hand/pointfree.wasm \
  /path/to/HilbertExamples.v > /tmp/pointfree-hand/HandCompiledExamples.v
~~~

## Rebuild or recover the paper

The same Literate Kotlin extractor provides the Kotlin highlighting and the LaTeX weave. The PDF build uses Pygments, Pandoc, LuaLaTeX, latexmk and Biber. It checks the bibliography links and both attachments before publishing `HandCompile.pdf` here. The generated TeX stays in the chosen build directory.

~~~sh
python3 build.py pdf /tmp/pointfree-hand/paper
mkdir -p /tmp/pointfree-hand/recovered
texlua ../extract-pdf.lua HandCompile.pdf /tmp/pointfree-hand/recovered comparison
~~~

The two PDF attachments are the complete manuscript and its target module. [Kotlin kernel](../typechecker.lkt) · [Earlier Wasm port](../wasm-port/README.md)
