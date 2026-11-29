local expected = table.concat({
  "Alexander Kuklev · https://orcid.org/0009-0004-1019-4205 · a@kuklev.com · Radboud Univ. Nijmegen, Department of Software Science",
  "Pavel Sokolov · https://orcid.org/0009-0001-6922-2870 · ppsokolov@hse.ru · HSE University, Laboratory of Theoretical Computer Science",
  "GPT6 · OpenAI"}, "\n")
for _, path in ipairs(arg) do
  local doc = assert(pdfe.open(path))
  local bytes = pdfe.getinfo(doc).Author:gsub("\\([0-7][0-7][0-7])",
    function(octal) return string.char(tonumber(octal, 8)) end)
  assert(bytes:sub(1,2) == string.char(254,255))
  local chars = {}
  for i = 3, #bytes, 2 do chars[#chars+1] = utf8.char(bytes:byte(i)*256+bytes:byte(i+1)) end
  assert(table.concat(chars) == expected)
  local uris, annotations = {}, pdfe.getpage(doc,1).Annots
  for i = 1, #annotations do
    local action = annotations[i].A
    if action and action.URI then uris[action.URI] = true end
  end
  for _, value in ipairs({"https://orcid.org/0009-0004-1019-4205", "https://orcid.org/0009-0001-6922-2870",
                          "mailto:a@kuklev.com", "mailto:ppsokolov@hse.ru"}) do assert(uris[value], value) end
  assert(not uris["a@kuklev.com"] and not uris["ppsokolov@hse.ru"])
  print(path, "3 multiline author records, 2 ORCID links, 2 email links")
end
