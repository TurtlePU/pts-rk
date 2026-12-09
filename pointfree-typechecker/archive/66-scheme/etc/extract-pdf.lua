-- Recover the published sources of a pointfree typechecker edition.
local lfs = require("lfs")
local pdf, directory = arg[1], arg[2]
assert(pdf and directory, "usage: texlua extract-pdf.lua PAPER.pdf DIRECTORY [kotlin|rust|wat|comparison]")
local document = assert(pdfe.open(pdf))
local entries = assert(pdfe.getcatalog(document).Names.EmbeddedFiles.Names)
local sources = {
    kotlin = {"typechecker.lkt", "typechecker.kt", "helpers.kt", "pointfree.wat", "preamble.tex"},
    rust = {"hilbert.rs", "hilbert.table", "verify.rs"},
    wat = {"hilbert.wat", "verify.mjs"},
    comparison = {"HandCompile.lkt", "pointfree.wat"},
}
local edition = arg[3] or "kotlin"
local current = false
for i = 1, #entries, 2 do
    if entries[i] == "typechecker.wat" then current = true end
end
if current then
    sources.kotlin = {"typechecker.lkt", "typechecker.wat", "typechecker.kt", "helpers.kt", "preamble.tex"}
end
if lfs.attributes(directory, "mode") ~= "directory" then assert(lfs.mkdir(directory)) end
local expected = {}
for _, name in ipairs(assert(sources[edition], "unknown edition")) do expected[name] = true end
local importsWat, embedsPreamble = false, false
for i = 1, #entries, 2 do
    local name, spec = entries[i], entries[i+1]
    local key = edition == "kotlin" and name:lower() or name
    assert(expected[key] and spec.F == name, "unexpected attachment " .. name)
    expected[key] = nil
    local data = assert(pdfe.readwholestream(spec.EF.F, true))
    local folder = directory
    if current then
        if key == "helpers.kt" or key == "typechecker.kt" or key == "preamble.tex" then
            folder = directory .. "/etc"
        end
    elseif edition == "kotlin" and key == "typechecker.lkt" then
        importsWat = data:find("%%source%[wat%]") ~= nil
        embedsPreamble = data:match("\nlualatex:%s*preamble%.tex%s*\n") ~= nil
    elseif edition == "kotlin" and key == "pointfree.wat" then
        folder = directory .. "/wasm-from-kotlin"
    end
    if lfs.attributes(folder, "mode") ~= "directory" then assert(lfs.mkdir(folder)) end
    local file = assert(io.open(folder .. "/" .. name, "wb"))
    assert(file:write(data))
    assert(file:close())
end
if not current and edition == "kotlin" and not importsWat then expected["pointfree.wat"] = nil end
if not current and edition == "kotlin" and not embedsPreamble then expected["preamble.tex"] = nil end
assert(not next(expected), "missing source attachment")
pdfe.close(document)
