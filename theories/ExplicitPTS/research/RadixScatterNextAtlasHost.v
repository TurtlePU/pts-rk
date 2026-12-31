From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames
 RadixScatterNextResolve RadixScatterNextAtlasStream RadixScatterNextSeams.
From PTSrk.ExplicitPTS.research Require RadixScatterNextPrefixPorts RadixScatterNextPrefixLine RadixScatterNextSeamPorts RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixScatterNextPrefixPorts.
Module M:=RadixScatterNextSeamPorts.
Inductive frame:Set:=Walk|Paint|Push(b:bool)|Painted|Seed|AfterPrefix|AfterSeams|Save|Labeled.
Inductive symbol:Set:=Old(s:P.symbol)|Mark(c:M.command)|New(k:frame).
Definition sort s:=Old(P.Sort s).
Definition mark s:=match s with M.Sort a=>sort a|M.Cmd(M.Slice b)=>Old(P.Cmd(P.Slice b))|M.Cmd c=>Mark c end.
Definition decode s:=match s with Old(P.Sort a)=>Some(M.Sort a)|Old(P.Cmd(P.Slice b))=>Some(M.Cmd(M.Slice b))|Mark(M.Slice _)=>None|Mark c=>Some(M.Cmd c)|_=>None end.
Definition positive s:=match s with Old a=>P.positive a|Mark c=>M.positive(M.Cmd c)|New Painted|New Labeled=>true|_=>false end.
Definition arity s:=match s with Old a=>P.arity a|Mark c=>M.arity(M.Cmd c)|New Walk|New Painted|New AfterSeams|New Save|New Labeled=>2|New Seed|New AfterPrefix=>3|_=>1 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} k(ws:list(term symbol A)):=node(New k)ws.
Definition z {A:Set}:term symbol A:=node(sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(sort(RadixPorts.Digit b))[t].
Definition cell {A:Set}(head tail:term symbol A):=node(sort RadixPorts.Branch)[head;tail].
Definition marked_rule x y:=match decode x,decode y with Some a,Some b=>option_map(place mark)(M.table a b)|_,_=>None end.
Definition extra(x:symbol)(y:frame):option(graph symbol nat):=match x,y with
 |Old(P.Sort RadixPorts.Branch),Walk=>Some(equation(v 2)(bus Paint[bus Seed[v 0;v 1;v 3]]))
 |Old(P.Sort RadixPorts.EndKey),Walk=>Some(equation(bus Labeled[v 0;z])(v 1))
 |Old(P.Sort(RadixPorts.Digit b)),Paint=>Some(equation(v 0)(bus Paint[bus(Push b)[v 1]]))
 |Old(P.Sort RadixPorts.EndKey),Paint=>Some(equation(bus Painted[z;z])(v 0))
 |New Painted,Push b=>Some(equation(bus Painted[bit b(v 0);bit false(v 1)])(v 2))
 |New Painted,Seed=>Some(equation(v 2)(node(Old(P.Cmd P.Scan))[v 1;bus AfterPrefix[v 0;v 3;v 4]]))
 |Old(P.Cmd P.Done),AfterPrefix=>Some(equation(v 0)(node(Mark M.Scan)[v 1;bus AfterSeams[v 2;v 3]]))
 |Mark M.Done,AfterSeams=>Some(equation(v 2)(bus Walk[v 0;bus Save[v 1;v 3]]))
 |New Labeled,Save=>Some(equation(bus Labeled[v 0;cell(v 2)(v 1)])(v 3))
 |_,_=>None end.
Definition table x y:=match y with New k=>extra x k|Old b=>match x with Old a=>option_map(place Old)(P.table a b)|_=>None end|Mark c=>marked_rule x y end.
Lemma mark_pol s:positive(mark s)=M.positive s.
Proof. destruct s as[a|c];[reflexivity|destruct c;reflexivity]. Qed.
Lemma mark_arity s:arity(mark s)=M.arity s.
Proof. destruct s as[a|c];[reflexivity|destruct c;reflexivity]. Qed.
Lemma decode_mark s:decode(mark s)=Some s.
Proof. destruct s as[a|c];[reflexivity|destruct c;reflexivity]. Qed.
Lemma mark_decode s a:decode s=Some a->mark a=s.
Proof. destruct s as[[j|k]|k|k];try destruct k;cbn;try discriminate;intros E;inversion E;reflexivity. Qed.
Lemma mark_hit a b rhs:M.table a b=Some rhs->table(mark a)(mark b)=Some(place mark rhs).
Proof.
 destruct b as[b|b].
 - destruct a as[a|a].
   + destruct a,b;repeat match goal with b:bool|-_=>destruct b end;try discriminate;intros E;inversion E;subst;reflexivity.
   + destruct a,b;try discriminate;repeat match goal with b:bool|-_=>destruct b end;discriminate.
 - assert(H:forall n,M.table a(M.Cmd n)=Some rhs->marked_rule(mark a)(mark(M.Cmd n))=Some(place mark rhs)).
   { intros n E;unfold marked_rule;rewrite !decode_mark,E;reflexivity. }
   destruct b;try apply H. destruct a as[a|a];[destruct a|destruct a];discriminate.
Qed.

Definition good p n rhs:=intact positive arity p n rhs /\ size rhs<=5.
Lemma copied {X:Set}(i:X->symbol)(pol:X->bool)(ar:X->nat)(src:X->X->option(graph@{Set Set Set Set} X nat))
 (Pol:forall s,positive(i s)=pol s)(Ar:forall s,arity(i s)=ar s)(Sig:rules_well_formed pol ar src 5):
 forall x y g,option_map(place i)(src x y)=Some g->good(i x)(i y)g.
Proof. intros x y g E;split;[eapply inherit;eauto|];destruct(src x y)as[r|]eqn:R;try discriminate;inversion E;rewrite regraph_size;destruct(Sig _ _ _ R)as(_&_&_&_&_&H);exact H. Qed.
Lemma marked_side x y g:marked_rule x y=Some g->good x y g.
Proof. unfold marked_rule;destruct(decode x)eqn:X,(decode y)eqn:Y;try discriminate;intro E;rewrite <-(mark_decode _ X),<-(mark_decode _ Y);exact(@copied _ mark _ _ _ mark_pol mark_arity M.signature _ _ _ E). Qed.
Definition checked p c:=match extra p c with None=>true|Some g=>positive p && negb(positive(New c)) && conserved(free_names g)(seq 0(arity p+arity(New c))) && bound_ok g && graph_arity arity g && (size g<=?5)end.
Lemma extra_rules p c:checked p c=true.
Proof. destruct p as[[s|j]|j|j],c;try destruct s;try destruct j;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 5.
Proof. intros x y g E;assert(G:good x y g).
 { destruct y as[b|b|c];[destruct x as[a|a|a];try discriminate;eapply(@copied _ Old _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)P.signature);exact E|apply marked_side,E|].
   pose proof(extra_rules x c)as H;unfold checked in H;change(extra x c=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
   destruct H as [[[[[Pol N] F] B] A] L];unfold good,intact;repeat split;auto using conservation,internal_ok. } unfold good,intact in G;tauto. Qed.
Definition word {A:Set} bs:=rename sort(@RadixPorts.bits A bs).
Definition raw {A:Set} f v:=rename sort(@view_wire A f v).
Definition atlas {A:Set} f vs:=rename sort(@atlas_wire A f vs).
Definition strips {A:Set} f rs:=rename Old(@P.marked A f rs).
Definition seamed {A:Set} k f rs:=rename mark(@M.rows A k f rs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Lemma sub_word {A B:Set}(t:A->term symbol B)bs:sub_term t(word bs)=word bs.
Proof. induction bs;[reflexivity|change(bit a(sub_term t(word bs))=bit a(word bs));now rewrite IHbs]. Qed.
Lemma sub_raw {A B:Set}(t:A->term symbol B) f v:sub_term t(raw f v)=raw f v.
Proof. induction v as[|[s n]v IH];[reflexivity|].
 change(cell(node(sort RadixPorts.Single)[sub_term t(word(digits f s));sub_term t(word(digits f n))])(sub_term t(raw f v))=
 cell(node(sort RadixPorts.Single)[word(digits f s);word(digits f n)])(raw f v));now rewrite !sub_word,IH. Qed.
Lemma sub_strips {A B:Set}(t:A->term symbol B) f rs:sub_term t(strips f rs)=strips f rs.
Proof. induction rs as[|p rs IH];[reflexivity|].
 change(cell(node(Old(P.Cmd(P.Slice(live p))))[sub_term t(rename Old(P.word(digits f(lower p))));sub_term t(rename Old(P.word(digits f(upper p))));sub_term t(rename Old(P.word(digits f(source p))))])(sub_term t(strips f rs))=
 cell(node(Old(P.Cmd(P.Slice(live p))))[rename Old(P.word(digits f(lower p)));rename Old(P.word(digits f(upper p)));rename Old(P.word(digits f(source p)))])(strips f rs)).
 unfold P.word;rewrite !rename_twice;change (cell(node(Old(P.Cmd(P.Slice(live p))))[sub_term t(word(digits f(lower p)));sub_term t(word(digits f(upper p)));sub_term t(word(digits f(source p)))])(sub_term t(strips f rs))=
 cell(node(Old(P.Cmd(P.Slice(live p))))[word(digits f(lower p));word(digits f(upper p));word(digits f(source p))])(strips f rs));now rewrite !sub_word,IH. Qed.
Lemma seam_word {A:Set} bs:rename mark(@M.word A bs)=word bs.
Proof. unfold M.word;rewrite rename_twice;reflexivity. Qed.
Lemma pre_word {A:Set} bs:rename Old(@P.word A bs)=word bs.
Proof. unfold P.word;rewrite rename_twice;reflexivity. Qed.
Lemma same_strips {A:Set} f rs:rename mark(@M.inputs A f rs)=strips f rs.
Proof. induction rs as[|p rs IH];[reflexivity|]. unfold strips in *;cbn[M.inputs M.cell M.bus P.marked P.cell P.bus rename map].
 rewrite !seam_word,!pre_word,IH;reflexivity. Qed.
Lemma sub_seamed {A B:Set}(t:A->term symbol B)k f rs:sub_term t(seamed k f rs)=seamed k f rs.
Proof. induction rs as[|p rs IH];[reflexivity|]. unfold seamed in *;cbn [M.rows M.cell M.bus rename map sub_term].
 rewrite !seam_word,!sub_word,IH;reflexivity. Qed.
Definition pre_start {A:Set} f v(o:term symbol A):=equation(raw f v)(node(Old(P.Cmd P.Scan))[word(digits f 0);o]).
Definition pre_end {A:Set} f v(o:term symbol A):=equation(node(Old(P.Cmd P.Done))[strips f(prefix 0 v)])o.
Lemma prefix_line {A:Set} f v(o:term symbol A):extent v<2^f->
 line(pre_start f v o)((4*f+8)*length v+f+2)(pre_end f v o).
Proof. intro Fit;pose proof(@RadixScatterNextPrefixLine.scan_view unit f v 0(var tt)Fit)as Run.
 pose proof(@RadixScatterNextLinearTrace.install _ _ unit A Old P.positive positive P.table table (fun _=>eq_refl)
 (fun p n g E=>f_equal (option_map(place Old)) E)(fun _=>o)_ _ _ Run)as R.
 change (line(equation(sub_term(fun _:unit=>o)(rename Old(rename P.Sort(view_wire f v))))
 (node(Old(P.Cmd P.Scan))[sub_term(fun _:unit=>o)(rename Old(P.word(digits f 0)));o]))
 ((4*f+8)*length v+f+2)(equation(node(Old(P.Cmd P.Done))[sub_term(fun _:unit=>o)(strips f(prefix 0 v))])o))in R.
 rewrite rename_twice,pre_word,sub_word,sub_strips in R;fold sort in R;fold (@raw unit f v) in R.
 rewrite sub_raw in R;exact R. Qed.
Definition seam_start {A:Set} k f v(o:term symbol A):=equation(strips f(prefix 0 v))(node(Mark M.Scan)[word(mask k f);o]).
Definition seam_end {A:Set} k f v(o:term symbol A):=equation(node(Mark M.Done)[word(mask k f);seamed k f(prefix 0 v)])o.
Lemma seam_line {A:Set} k f v(o:term symbol A):k<=f->extent v<2^f->
 line(seam_start k f v o)((4*f+8)*length v+1)(seam_end k f v o).
Proof. intros K Fit;pose proof(@M.scan_rows unit k f(prefix 0 v) K (@M.prefix_bounds f v 0 Fit)(var tt))as Run;rewrite M.prefix_length in Run.
 pose proof(@RadixScatterNextLinearTrace.install _ _ unit A mark M.positive positive M.table table mark_pol mark_hit(fun _=>o)_ _ _ Run)as R.
 change (line(equation(sub_term(fun _:unit=>o)(rename mark(M.inputs f(prefix 0 v))))
 (node(Mark M.Scan)[sub_term(fun _:unit=>o)(rename mark(M.word(mask k f)));o]))
 ((4*f+8)*length v+1)(equation(node(Mark M.Done)[sub_term(fun _:unit=>o)(rename mark(M.word(mask k f)));sub_term(fun _:unit=>o)(seamed k f(prefix 0 v))])o))in R.
 now rewrite same_strips,!seam_word,!sub_word,sub_strips,sub_seamed in R. Qed.
Print Assumptions signature.
Print Assumptions prefix_line.
Print Assumptions seam_line.
Lemma zero_digits f:digits f 0=repeat false f.
Proof. induction f;[reflexivity|change(false::digits f 0=false::repeat false f);now rewrite IHf]. Qed.
Lemma paint_line {A:Set} bs:forall(o:term symbol A),
 line(equation(word bs)(bus Paint[o]))(2*length bs+1)(equation(bus Painted[word bs;word(repeat false(length bs))])o).
Proof. induction bs as[|b bs IH];intro o.
 - apply RadixScatterNextLinearTrace.once;reflexivity.
 - cbn [length];replace(2*S(length bs)+1)with(S((2*length bs+1)+1))by lia.
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|];eapply RadixScatterNextLinearTrace.join;[apply (IH(bus(Push b)[o]))|apply RadixScatterNextLinearTrace.once;reflexivity].
Qed.
Fixpoint labels {A:Set} k f(vs:list view):term symbol A:=match vs with []=>z|v::tl=>cell(seamed k f(prefix 0 v))(labels k f tl)end.
Definition begin_atlas {A:Set} k f vs(o:term symbol A):=equation(atlas f vs)(bus Walk[word(mask k f);o]).
Definition end_atlas {A:Set} k f vs(o:term symbol A):=equation(bus Labeled[word(mask k f);labels k f vs])o.
Definition atlas_charge f vs:=(8*f+16)*piece_count vs+(3*f+9)*length vs+1.
Theorem annotate {A:Set} k f vs:k<=f->Forall(fun v=>extent v<2^f)vs->forall(o:term symbol A),
 line(begin_atlas k f vs o)(atlas_charge f vs)(end_atlas k f vs o).
Proof. intros K Fit;induction Fit as[|v tl Size All IH];intro o.
 - unfold atlas_charge,piece_count;cbn [length map fold_right];rewrite !Nat.mul_0_r;apply RadixScatterNextLinearTrace.once;reflexivity.
 - set(sv:=bus Save[seamed k f(prefix 0 v);o]).
   set(end_seam:=bus AfterSeams[atlas f tl;o]).
   set(end_prefix:=bus AfterPrefix[word(mask k f);atlas f tl;o]).
   set(seed:=bus Seed[raw f v;atlas f tl;o]).
   pose proof(@paint_line A(mask k f)seed)as PaintIt;rewrite (M.mask_width K),<-zero_digits in PaintIt.
   pose proof(@prefix_line A f v end_prefix Size)as Prefix.
   pose proof(@seam_line A k f v end_seam K Size)as Seam.
   specialize(IH sv).
   assert(B:atlas_charge f(v::tl)=S((2*f+1)+S(((4*f+8)*length v+f+2)+S(((4*f+8)*length v+1)+S(atlas_charge f tl+1))))).
   { unfold atlas_charge,piece_count;cbn [length map fold_right];rewrite Nat.mul_add_distr_l;nia. }
   rewrite B. eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[exact PaintIt|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[exact Prefix|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[exact Seam|].
   eapply RadixScatterNextLinearTrace.fire;[reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[exact IH|].
   apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Theorem all_views {A:Set} k f vs(o:term symbol A):k<=f->Forall(fun v=>extent v<2^f)vs->
 let c:=atlas_charge f vs in RAMPortTrace.path positive table(begin_atlas k f vs o)c c(end_atlas k f vs o) /\
 forall v,In v vs->M.selected k(prefix 0 v)=crossing_blocks 0(widths v)(2^k).
Proof. intros K F;split;[apply RadixScatterNextLinearTrace.trace,annotate;assumption|].
 intros v _;rewrite M.selected_pieces;apply nomination_exact;pose proof(Nat.pow_nonzero 2 k ltac:(lia));lia. Qed.
Print Assumptions all_views.
