local doc = assert(pdfe.open(arg[1]))
for i=1,pdfe.getnofpages(doc) do
  local page = pdfe.getpage(doc,i)
  local annots = pdfe.getarray(page, 'Annots')
  if annots then
    for j=0,#annots-1 do
      local a = pdfe.getdictionary(annots,j)
      if a then
        local act = pdfe.getdictionary(a,'A')
        if act then
          local url = pdfe.getstring(act,'URI')
          local file = pdfe.getstring(act,'F')
          if not file then
            local f = pdfe.getdictionary(act,'F')
            if f then file=pdfe.getstring(f,'F') end
          end
          local target = url or file
          if target then io.write(i,'\t',target,'\n') end
        end
      end
    end
  end
end
