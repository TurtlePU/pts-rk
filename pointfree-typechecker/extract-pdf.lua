-- Recover the published sources of a pointfree typechecker edition.
local pdf, directory = arg[1], arg[2]
assert(pdf and directory, "usage: texlua extract-pdf.lua PAPER.pdf DIRECTORY [kotlin|rust|wat|comparison]")
local document = assert(pdfe.open(pdf))
local entries = assert(pdfe.getcatalog(document).Names.EmbeddedFiles.Names)
local sources = {
    kotlin = {"Typechecker.lkt", "Typechecker.kt", "Helpers.kt"},
    rust = {"hilbert.rs", "hilbert.table", "verify.rs"},
    wat = {"hilbert.wat", "verify.mjs"},
    comparison = {"HandCompile.lkt", "pointfree.wat"},
}
local expected = {}
for _, name in ipairs(assert(sources[arg[3] or "kotlin"], "unknown edition")) do expected[name] = true end
for i = 1, #entries, 2 do
    local name, spec = entries[i], entries[i+1]
    assert(expected[name] and spec.F == name, "unexpected attachment " .. name)
    expected[name] = nil
    local file = assert(io.open(directory .. "/" .. name, "wb"))
    local data = assert(pdfe.readwholestream(spec.EF.F, true))
    assert(file:write(data))
    assert(file:close())
end
assert(not next(expected), "missing source attachment")
pdfe.close(document)
