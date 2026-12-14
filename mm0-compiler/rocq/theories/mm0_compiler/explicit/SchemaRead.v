From Stdlib Require Import List PeanoNat Bool NArith Lia.
From PTSrk.MM0Compiler.Explicit Require MMBRead OperatorTable MacroInstance ScopeMasks.
Import ListNotations.

Record descriptor:=Desc { sort:nat; bound:bool; mask:N }.
Definition unpack w:=Desc (N.to_nat (w mod 128)) (N.testbit w 7) (w/256)%N.
Record shape:=Shape { formals:list descriptor; result_sort:nat }.
Definition signature ds result:=OperatorTable.Sig (map mask ds) result (length (filter bound ds)).
Record term:=Term { key:nat; sort_of:nat; name:option nat }.
Record arena:=Arena { saved:nat->option term; slots:nat; atoms:nat; nodes:nat; program:list OperatorTable.raw }.
Definition empty:=Arena (fun _=>None) 0 0 0 [].
Definition put {A} (f:nat->A) i x j:=if i=?j then x else f j.
Definition remember s i x:=Arena (put (saved s) i x) (slots s) (atoms s) (nodes s) (program s).
Definition push s x:=Arena (put (saved s) (slots s) x) (S(slots s)) (atoms s) (nodes s) (program s).
Definition emit s x:=Arena (saved s) (slots s) (atoms s) (S(nodes s)) (x::program s).
Definition leaf s sort (atom:bool) :=
 let k:=slots s in let i:=atoms s in
 let e:=Term (nodes s) sort (if atom then Some i else None) in
 let t:=push (emit s (if atom then OperatorTable.atom i else OperatorTable.param k)) (Some e) in
 (Arena (saved t) (slots t) (if atom then S i else i) (nodes t) (program t),e).
Definition start ds:=fold_left (fun s d=>fst(leaf s (sort d) (bound d))) ds empty.
Record frame:=Frame { head:nat; result:nat; todo:list descriptor; args:list term; keys:list nat; slot:option nat }.
Definition make s f :=
 let e:=Term (nodes s) (result f) None in
 let t:=emit s (OperatorTable.head (head f) (rev (keys f)) (map key (rev (args f)))) in
 (match slot f with Some i=>remember t i (Some e)|None=>t end,e).
Record machine:=Machine { mem:arena; frames:list frame; roots:list term; ready:bool }.
Fixpoint deliver s e fs rs:option machine:=match fs with []=>Some(Machine s [] (e::rs) false)
 | f::tail=>match todo f with []=>None|d::rest=>
 if (sort_of e=?sort d) && (negb(bound d)||match name e with Some _=>true|_=>false end) then
 let names:=match bound d,name e with true,Some a=>a::keys f|_,_=>keys f end in
 let g:=Frame (head f) (result f) rest (e::args f) names (slot f) in
 match rest with []=>let '(u,x):=make s g in deliver u x tail rs
 | _=>Some(Machine s (g::tail) rs false) end else None end end.
Definition step (ops:nat->option shape) (can_dummy:nat->bool) def m w :=
 let k:=w mod 64 in let n:=w/64 in let s:=mem m in
 if k=?54 then match frames m,roots m with [],_::_=>
 if negb def && (n=?0) && negb(ready m) then Some(Machine s [] (roots m) true) else None|_,_=>None end
 else if negb(ready m) && match frames m with []=>true|_=>false end then None else
 match k with
 |48|49=>match ops n with Some op=>
 let store:=k=?49 in let f:=Frame n (result_sort op) (formals op) [] [] (if store then Some(slots s) else None) in
 let t:=if store then push s None else s in
 match formals op with []=>let '(u,e):=make t f in deliver u e (frames m) (roots m)
 | _=>Some(Machine t (f::frames m) (roots m) false) end |_=>None end
 |50=>match saved s n with Some e=>deliver s e (frames m) (roots m)|None=>None end
 |51=>if def && can_dummy n && (atoms s<?55) then let '(t,e):=leaf s n true in deliver t e (frames m) (roots m) else None
 |_=>None end.
Fixpoint run o flags def ws m:=match ws with []=>match frames m,roots m with [],_::_=>
 if ready m then None else Some m|_,_=>None end|w::rest=>match step o flags def m w with
 | Some t=>run o flags def rest t|_=>None end end.
Definition parse ops flags def ds ws:=run ops flags def ws (Machine (start ds) [] [] true).
Definition postorder m:=rev (program (mem m)).
Definition roots_in_order m:=rev (roots m).
(** The postorder variable numbers are addresses in this declaration. The
    premises are recovered in reverse order after its conclusion. *)
Definition row_terms m:=match roots_in_order m with
| []=>None|g::hs=>Some(key g,map key (rev hs)) end.
Definition checked_code ops sig_ n xs:=match OperatorTable.build ops sig_ n xs 0 OperatorTable.empty_store with
 | Some(p,_)=>Some p|None=>None end.
Definition decoded ops layout flags (provable:nat->bool) decl ds result words n:=match parse layout flags decl ds words with
 | None=>None |Some m=>let code:=postorder m in
 if (decl || forallb (fun e=>provable (sort_of e)) (roots m)) && forallb (OperatorTable.all_keys n) code then
 match checked_code ops (signature ds result) n code,row_terms m with
 | Some p,Some(goal,hs)=>Some(p,goal,hs)|_,_=>None end else None end.
Theorem source_declaration ops shapes flags provable ds ret ws n p goal hs :
 OperatorTable.dictionary ops->decoded ops shapes flags provable false ds ret ws n=Some(p,goal,hs)->
 Forall (MacroInstance.legal n) p.
Proof. intros D;unfold decoded;destruct (parse shapes flags false ds ws) as [m|];try discriminate.
 destruct (_ && _) eqn:K;try discriminate;apply andb_true_iff in K as [_ K];unfold checked_code.
 destruct (OperatorTable.build _ _ _ _ _ _) as [[q res]|] eqn:B;try discriminate.
 destruct (row_terms m) as [[g rs]|];try discriminate;intros [= <- <- <-].
 assert (F:Forall (OperatorTable.keys_ok n) (postorder m)).
 { apply Forall_forall;intros x I;apply OperatorTable.all_known,(proj1 (forallb_forall _ _) K),I. }
 exact (proj1 (OperatorTable.built _ _ _ _ n _ _ _ _ D (OperatorTable.empty_correct _) F B)). Qed.

(** Both branches of a definition use the same decoder as a theorem. The
    end of a definition unifier must close one body of the declared sort. *)
Definition read_definition ops layout flags ds z ret ws:=match parse layout flags true ds ws with
 |Some m=>match roots m with [e]=>if sort_of e=?z then
 OperatorTable.install ops (OperatorTable.defined_head (signature ds ret) 55 (postorder m) (key e))
 else None|_=>None end|_=>None end.
Theorem earlier_definitions ops shapes flags ds z ret ws more : OperatorTable.dictionary ops->
 read_definition ops shapes flags ds z ret ws=Some more->OperatorTable.dictionary more.
Proof. intros D;unfold read_definition;destruct (parse _ _ _ _ _) as [m|];try discriminate;
 destruct (roots m) as [|e [|u rest]];try discriminate;destruct (_=?_);try discriminate;apply OperatorTable.installed,D. Qed.
Print Assumptions source_declaration.
Print Assumptions earlier_definitions.

Record library:=Lib { dict:OperatorTable.operators; shapes:list shape; sorts:list nat; public_heads:nat }.
Definition initial:=Lib [] [] [] 0.
Definition flag ss i b:=Nat.testbit (nth i ss 0) b.
Definition may_dummy ss i:=(i<?length ss)&&negb(flag ss i 1 || flag ss i 3).
Definition descriptors_ok ss ds:=let fix go n xs:=match xs with []=>true|d::rest=>
 (sort d<?length ss) && if bound d then
 (n<?55) && negb(flag ss (sort d) 1) && (mask d=?2^N.of_nat n)%N && go (S n) rest
 else (mask d<?2^N.of_nat n)%N && go n rest end in go 0 ds.
Fixpoint prim_args ds k a:=match ds with []=>[]|d::rest=>if bound d then
 OperatorTable.bound_arg a::prim_args rest (S k) (S a) else OperatorTable.regular_arg k::prim_args rest (S k) a end.
Definition shape_at lib h:=nth_error (rev (shapes lib)) h.
Definition add lib (r:MMBRead.row) :=let k:=MMBRead.kind r in let ss:=sorts lib in
 if k=?4 then match MMBRead.result r with Some f=>
 Some (Lib (dict lib) (shapes lib) (ss++[N.to_nat f]) (public_heads lib)) |None=>None end
 else match MMBRead.result r with None=>None|Some w=>
 let ret:=unpack w in let ds:=map unpack (MMBRead.args r) in let sig_:=signature ds (mask ret) in
 if descriptors_ok ss ds && negb(bound ret) && (sort ret<?length ss) && negb(flag ss (sort ret) 0)
 && (mask ret<?2^N.of_nat(OperatorTable.atoms sig_))%N then
 let next:=match MMBRead.schema r with Some ws=>
 read_definition (dict lib) (shape_at lib) (may_dummy ss) ds (sort ret) (mask ret) ws
 |None=>let names:=map sort (filter bound ds) in
 OperatorTable.install (dict lib) (OperatorTable.primitive_head sig_ (fun j=>nth j names 0) (public_heads lib) (prim_args ds 0 0)) end in
 option_map (fun ops=>Lib ops (Shape ds (sort ret)::shapes lib) ss (if k=?5 then S(public_heads lib) else public_heads lib)) next
 else None end.
Lemma grows lib r t : OperatorTable.dictionary (dict lib)->add lib r=Some t->OperatorTable.dictionary (dict t).
Proof. intros D;unfold add;destruct (_=?4);destruct (MMBRead.result r) as [v|];try discriminate;
 try (intros [= <-];exact D).
 destruct (_ && _);try discriminate;destruct (MMBRead.schema r) as [ws|].
 - destruct (read_definition _ _ _ _ _ _ _) as [ops|] eqn:E;try discriminate;intros [= <-].
   apply (earlier_definitions _ _ _ _ _ _ _ _ D E).
 - destruct (OperatorTable.install _ _) as [ops|] eqn:E;try discriminate;intros [= <-];eapply OperatorTable.installed;eassumption. Qed.

Definition theorem_row lib r:=let ds:=map unpack (MMBRead.args r) in let n:=length (filter bound ds) in
 match MMBRead.schema r with Some ws=>if descriptors_ok (sorts lib) ds then
 option_map (fun t=>(n,t)) (decoded (dict lib) (shape_at lib) (may_dummy (sorts lib)) (fun z=>flag (sorts lib) z 2) false ds 0%N ws n)
 else None|None=>None end.
Fixpoint select (rows:list MMBRead.row) lib wanted:=match rows with []=>None|r::rest=>
 let k:=MMBRead.kind r in if (k=?4)||(k=?5)||(k=?13) then match add lib r with
 |Some next=>select rest next wanted|None=>None end else
 if (k=?6)&&(wanted=?0) then theorem_row lib r
 else if (k=?6)||(k=?2) then match wanted with 0=>None |S w=>select rest lib w end
 else if k=?14 then select rest lib wanted else None end.
Lemma selected rows : forall lib wanted n p goal hs,OperatorTable.dictionary (dict lib)->
 select rows lib wanted=Some(n,(p,goal,hs))->Forall (MacroInstance.legal n) p.
Proof. induction rows as [|r rows IH];intros lib wanted n p goal hs D;cbn [select];try discriminate.
 destruct (_ || _).
 - destruct (add lib r) as [next|] eqn:E;try discriminate;exact (IH next wanted _ _ _ _ (grows _ _ _ D E)).
 - destruct (_ && _).
   + unfold theorem_row;destruct (MMBRead.schema r) as [ws|];try discriminate;destruct (descriptors_ok _ _);try discriminate.
     destruct (decoded _ _ _ _ _ _ _ _ _) as [[[pr g] hyps]|] eqn:H;try discriminate.
     intros [= <- <- <- <-];eapply source_declaration;eassumption.
   + destruct (_ || _);[destruct wanted|destruct (_=?14)];try discriminate;apply IH,D. Qed.
Definition theorem_file m wanted:=match MMBRead.read m with Some rows=>select rows initial wanted|_=>None end.
Theorem file_instantiation m wanted n p g hs ds floor actual_atoms actuals :
 theorem_file m wanted=Some(n,(p,g,hs))->length actual_atoms=n->
 let caller:=MacroInstance.scan ds floor (fun j=>nth j actual_atoms 0) actuals p MacroInstance.initial in
 let callee:=MacroInstance.scan (fun _=>[]) n (fun j=>j) Scoped.formal p MacroInstance.initial in
 forall i,ScopedAlpha.equivalent ds (MacroInstance.values caller i)
   (Scoped.instance (MacroInstance.rename actual_atoms (MacroInstance.base_for ds floor actual_atoms actuals p))
     actuals (MacroInstance.values callee i))=true.
Proof. unfold theorem_file;destruct (MMBRead.read m) as [rows|];try discriminate;intros R <-.
 apply MacroInstance.declaration,(selected rows initial wanted _ _ g hs);[constructor|exact R]. Qed.
Print Assumptions file_instantiation.
