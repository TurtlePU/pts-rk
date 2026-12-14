From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixArgumentHost.
From PTSrk.ExplicitPTS.research Require RadixArgumentFlow RadixArgumentLayout RadixOperandTokenFlow RadixOperands RadixCatalog.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module J:=RadixArgumentFlow. Module F:=RadixOperandTokenFlow. Module L:=RadixArgumentLayout. Module B:=RadixBackendRelocate.
Definition nil {U:Set}:term label U:=node(Core(H.Eval M.Nil))[].
Definition input {U:Set} w m pt(h bank o:term label U):=equation(node(Core(F.data(B.New(B.Ready m))))[rename J.syntax pt;h;bank])
 (node(Core(H.Core(Q.Local Q.Start)))[node(Core(H.New H.Config))[J.bytes(digits w 0);o]]).
Definition archive {U:Set} m pt(h bank o:term label U):=node(Core(H.New(H.Archive m)))[rename J.syntax pt;h;bank;o].
Definition preserved {U:Set} m(h bank o:term label U):=node(New(Park m))[h;bank;o].
Definition operands lib:=RadixCatalog.catalog_text(RadixOperands.file_operands lib).
Definition args lib:=L.roots lib 0 [].
Definition tokens lib:=L.text(args lib)++operands lib.
Definition positions lib:=rev(L.directory(args lib)0).
Definition outlet {U:Set} w m lib(h bank o:term label U):=J.finish w(L.lib_size lib)(L.total(args lib))(positions lib)(preserved m h bank o).
Lemma nonempty lib:operands lib<>[]. Proof. unfold operands,RadixCatalog.catalog_text;intro N;apply app_eq_nil in N;destruct N;discriminate. Qed.
Lemma words_app {U:Set} w ts us(tail:term label U):J.words w(ts++us)tail=J.words w ts(J.words w us tail).
Proof. induction ts;cbn [J.words List.app];rewrite ?IHts;reflexivity. Qed.
Lemma frontend_words {U V:Set}(f:U->term label V)w ts:sub_term f(rename Core(F.word_bank w ts))=J.words w ts nil.
Proof. induction ts;[reflexivity|]. change(node(Core(H.Eval M.Cons))[sub_term f(J.bytes(digits(S(S w))(token_word a)));sub_term f(rename Core(F.word_bank w ts))]=
 node(Core(H.Eval M.Cons))[J.bytes(digits(S(S w))(token_word a));J.words w ts nil]);now rewrite J.ground,IHts. Qed.
Lemma prepare {U:Set} w src x m lib(h bank o:term label U):logical x=CompactRecords.library_node lib->T.width_ok src(@drawing U x)->
 src<=w->L.lib_size lib<2^w->exists d,W.path pos table(input w m(drawing x)h bank o)d d
 (equation(J.words w(operands lib)nil)(archive m(drawing x)h bank o)) /\d<=5*agents(@drawing U x)+(9*w+17)*L.lib_size lib+3*w+10.
Proof. intros Eq Width SW Fit;pose proof(@layout (term label U)x)as Rep;rewrite Eq in Rep.
 destruct(@F.catalog_words (term label U)m(drawing x)lib(var h)(var bank)(var o)src w Rep (@J.var_width U (term label U)src x Width)SW Fit)as[d[Path Cost]].
 pose proof(@transfer _ _ _ Core(fun v=>v)H.pos H.table(fun _=>eq_refl)core_hit _ _ _ _ Path)as Z.
 unfold F.entry,F.archive,graft in Z;cbn [place sub_graph rename sub_term map]in Z.
 rewrite rename_twice in Z;change(fun s=>Core(F.syntax s))with J.syntax in Z;rewrite !Q.ground in Z;
 change(sub_term(fun v:term label U=>v)(rename Core(F.bytes(digits w 0))))with(sub_term(fun v:term label U=>v)(J.bytes(digits w 0)))in Z;rewrite J.ground,frontend_words in Z.
 exists d;split;[exact Z|].
 assert(Size:agents(@drawing (term label U)x)=agents(@drawing U x)).
 { clear;induction x;cbn [drawing T.make agents map fold_right];rewrite !T.word_agents,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. }
 rewrite Size in Cost;exact Cost. Qed.
Lemma zero {U:Set} bs:forall(o:term label U),W.path pos table(equation(J.bytes bs)(node(New Zero)[o]))(O.timing bs)(O.timing bs)
 (equation(node(New Pair)[J.bytes bs;J.bytes(digits(length bs)0)])o).
Proof. induction bs;intros;[apply W.one,W.firing;reflexivity|].
 replace(O.timing(a::bs))with(1+(O.timing bs+1))by(unfold O.timing;cbn [length];lia);
 eapply W.step;[apply W.firing;reflexivity|];eapply W.link;[apply IHbs|apply W.one,W.firing;reflexivity]. Qed.
Lemma hand {U:Set} w m pt t ts(h bank o:term label U):W.path pos table(equation(J.words w(t::ts)nil)(archive m pt h bank o))
 (1+(1+(1+((2*w+1)+1))))(1+(1+(1+((2*w+1)+1))))
 (J.start w pt(J.words w(t::ts)nil)(preserved m h bank o)).
Proof.
 set(z:=token_word t);set(a:=Nat.odd z);set(b:=Nat.odd(Nat.div2 z));set(bits:=digits w(Nat.div2(Nat.div2 z))).
 set(tail:=J.words w ts(@nil U));set(o':=preserved m h bank o);set(k:=node(New(Build a b))[tail;rename J.syntax pt;o']).
 eapply W.step;[apply W.firing;reflexivity|];eapply W.step;[apply W.firing;reflexivity|];
 eapply W.step with(u:=equation(J.bytes bits)(node(New Zero)[k]));[apply W.firing;reflexivity|].
 pose proof(@zero U bits k)as R0;unfold O.timing,bits in R0;rewrite digits_length in R0;
 eapply W.link;[exact R0|apply W.one,W.firing;reflexivity].
Qed.
Theorem joint {U:Set} w src m pt lib(h bank o:term label U):
 T.represents pt(CompactRecords.library_node lib)->T.width_ok src pt->scoped_file lib=true->src<=w->2*L.lib_size lib<=2^w->
 exists d,W.path pos table(input w m pt h bank o)d d (equation(J.words w(tokens lib)nil)(outlet w m lib h bank o)) /\
 d<=5*agents pt+(24*w+src+60)*L.lib_size lib+10*w+29.
Proof. intros Rep Width Scoped SW Space;destruct(complete Rep)as[x[-> Eq]].
 assert(Pos:0<L.lib_size lib)by(destruct lib;unfold L.lib_size;cbn;lia).
 destruct(@prepare U w src x m lib h bank o(eq_sym Eq)Width SW ltac:(lia))as [a [Prep A0]].
 pose proof(@J.shared_arguments U w src(drawing x)lib(J.words w(operands lib)nil)(preserved m h bank o)Rep Width Scoped SW Space)as Arg.
 cbn zeta in Arg;destruct Arg as[b [Path B0]];exists(a+((1+(1+(1+((2*w+1)+1))))+b));split.
 - unfold tokens;rewrite words_app;eapply W.link;[exact Prep|]. eapply W.link;[|exact Path].
   destruct(operands lib)as [|t ts]eqn:E;[exfalso;exact(nonempty lib E)|apply hand].
 - replace((24*w+src+60)*L.lib_size lib)with((9*w+17)*L.lib_size lib+(15*w+src+43)*L.lib_size lib)by
   (generalize(L.lib_size lib);intros;nia);lia.
Qed.
Print Assumptions joint.
