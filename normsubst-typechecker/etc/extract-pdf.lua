-- Recover the checker and its supporting sources in the manuscript's directory layout.
local lfs = require("lfs")
local pdf, dir = arg[1], arg[2]
assert(pdf and dir, "usage: texlua extract-pdf.lua typechecker.pdf DIRECTORY")
local doc = assert(pdfe.open(pdf))
local files = assert(pdfe.getcatalog(doc).Names.EmbeddedFiles.Names)
local paths = {
    ["typechecker.lkt"] = "typechecker.lkt", ["typechecker.wat"] = "typechecker.wat",
    ["typechecker.kt"] = "etc/typechecker.kt", ["helpers.kt"] = "etc/helpers.kt",
    ["preamble.tex"] = "etc/preamble.tex",
    ["Compare.kt"] = "etc/Compare.kt", ["compare.mjs"] = "etc/compare.mjs",
    ["KernelExamples.v"] = "etc/KernelExamples.v",
}
for _, subdir in ipairs({dir, dir .. "/etc"}) do
    if lfs.attributes(subdir, "mode") ~= "directory" then assert(lfs.mkdir(subdir)) end
end
for i = 1, #files, 2 do
    local name, spec = files[i], files[i+1]
    local path = assert(paths[name], "Unexpected attachment: " .. name)
    assert(spec.F == name, "Inconsistent attachment name")
    local data = assert(pdfe.readwholestream(spec.EF.F, true))
    local output = assert(io.open(dir .. "/" .. path, "wb"))
    assert(output:write(data))
    assert(output:close())
    paths[name] = nil
end
assert(not next(paths), "Missing source attachment")
pdfe.close(doc)
