(** Existence at an arbitrary scoped input pair from strict original children.
    Reconstructed functions are inspected after both child packets are open. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticSourceModelWitnesses
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDomainSyntax.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace Packets Layers ScopedInputs LinkLeaves
 GradeDispatch HeadShapes PassStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Lemma pass_ren V H d s h x y c f : rename_formula f(pass V H d s h x y c)=
 pass (rn f V)(rn f H)(rn f d)(rn f s)(rn f h)(rn f x)(rn f y)(rn f c).
Proof. unfold pass,pass_args;rewrite fact_rename;reflexivity. Qed.
Definition read_previous G p n d s h Z (P:derives G(prior_result p n d s h))
 (go:forall J f,mv G J f->forall x y c,
 derives J(pass (move f p 0)(move f p 1)(rn f d)(rn f s)(rn f h)x y c)->
 derives J(sc (move f p 4)(move f p 5)(rn f n)x)->derives J(sc (move f p 4)(move f p 5)(rn f n)y)->
 derives J(Le c (move f p 4))->derives J(rename_formula f Z)):derives G Z.
Proof. exact (open_packet _ _ _ _ _ _ _ _ _ P go). Qed.
Definition binder G p n d A s tag h (D:layer G p)(deg:derives G(Le d (p 4)))
 (sa:derives G(sc (p 4)(p 5)n A))(ss:derives G(sc (p 4)(p 5)(Succ n)s))
 (st:derives G(sc (p 4)(p 5)n tag))(sh:derives G(sc (p 4)(p 5)(Succ n)h))
 (P:derives G(prior_result p (Succ n) d s h)):
 derives G(result p n d (binary TLam A s)(binary TLam tag h)).
Proof. eapply (read_previous _ _ _ _ _ _ _ P);intros J f m x y c row X Y C.
 rewrite result_ren,!ArithmeticBinaryConstructors.binary_rename.
 eapply body_row;[exact (move_layer _ _ _ _ m D)|exact(m _ deg)| | | | |exact row|exact X|exact Y|exact C].
 all:first [pose proof(m _ sa)as a;rewrite sc_ren in a;exact a|pose proof(m _ ss)as a;rewrite sc_ren in a;exact a|
 pose proof(m _ st)as a;rewrite sc_ren in a;exact a|pose proof(m _ sh)as a;rewrite sc_ren in a;exact a].
Qed.
Definition after_children G p n d f u h v x y c z w e (D:layer G p)(degree:derives G(Le d (p 4)))
 (inputs:limits G (p 4)[f;u;h;v;x;y;c;z;w;e])
 (P:derives G(pass (p 0)(p 1)d f h x y c))(Q:derives G(pass (p 0)(p 1)d u v z w e))
 (X:derives G(sc (p 4)(p 5)n x))(Y:derives G(sc (p 4)(p 5)n y))
 (Z:derives G(sc (p 4)(p 5)n z))(W:derives G(sc (p 4)(p 5)n w)):
 derives G(result p n d (binary TApp f u)(binary TApp h v)).
Proof.
 pose (R:=link_total _ _ _ _ _ _ _ _ D degree X Y Z W).
 eapply (open_packet _ _ _ _ _ _ _ _ _ R);intros J j m v1 v2 flag link0 s1 s2 _.
 rewrite result_ren,!ArithmeticBinaryConstructors.binary_rename.
 eapply parent_row;[exact(move_layer _ _ _ _ m D)|exact(m _ degree)|exact(limits_move _ _ _ _ _ m inputs)|
 pose proof(m _ P)as a;rewrite pass_ren in a;exact a|pose proof(m _ Q)as a;rewrite pass_ren in a;exact a|
 exact link0|exact s1|exact s2].
Qed.
Lemma application G p n d f u h v (D:layer G p)(degree:derives G(Le d (p 4)))
 (base:limits G (p 4)[f;u;h;v])
 (P:derives G(prior_result p n d f h))(Q:derives G(prior_result p n d u v)):
 derives G(result p n d (binary TApp f u)(binary TApp h v)).
Proof.
 eapply (read_previous _ _ _ _ _ _ _ P);intros J j m x y c row X Y C.
 rewrite result_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof (m _ Q)as QQ;rewrite prior_result_ren in QQ.
 eapply (read_previous _ _ _ _ _ _ _ QQ);intros K g m2 z w e row2 Z W E.
 rewrite result_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof (m2 _ row)as row1;rewrite pass_ren in row1.
 pose proof(m2 _ X)as X';rewrite sc_ren in X'. pose proof(m2 _ Y)as Y';rewrite sc_ren in Y'.
 pose (cs:=limits_move _ _ _ _ _ m base).
 pose (ls:=limits_move _ _ _ _ _ m2 cs);cbn [map] in ls.
 eapply after_children;[exact(move_layer _ _ _ _ m2 (move_layer _ _ _ _ m D))|exact (m2 _ (m _ degree))|
 |exact row1|exact row2|exact X'|exact Y'|exact Z|exact W].
 cbn [limits] in ls|-*. repeat split;
 first [exact(fst ls)|exact(fst(snd ls))|exact(fst(snd(snd ls)))|exact(fst(snd(snd(snd ls))))|
 exact(field _ _ _ _ _ 1 X')|exact(field _ _ _ _ _ 1 Y')|exact(m2 _ C)|
 exact(field _ _ _ _ _ 1 Z)|exact(field _ _ _ _ _ 1 W)|exact E].
Qed.

Lemma step G p seed original n d s h (D:layer G p)(source:derives G(old seed original))
 (room:derives G(Le seed (p 4)))(deg:derives G(Le d seed))
 (S0:derives G(sc seed original n s))(H0:derives G(sc seed original n h))
 (rec:forall J f,mv G J f->forall k x y,
  derives J(sc (rn f seed)(rn f original) k x)->derives J(sc (rn f seed)(rn f original) k y)->
  derives J(Le (Succ x)(rn f s))->derives J(prior_result (move f p) k (rn f d) x y)):
 derives G(result p n d s h).
Proof.
 eapply (open_pair 1 1 _ _ _ _ _ _ _ source S0 H0);intros J f m t l ct cl eqt eql.
 rewrite result_ren. eapply pass_retarget;[exact eqt|exact eql|].
 pose (P:=move f p);pose (j:=rn f n);pose (r:=rn f d).
 pose (ctx:=move_layer _ _ _ _ m D).
 pose proof(m _ source)as M; unfold old in M;rewrite model_rename in M.
 pose (copy:=fun k x (e:derives J(sc (rn f seed)(rn f original) k x))=>
   carry _ _ _ _ _ Scope [k;x] M (previous ctx) (m _ room) e).
 pose (st:=scope_of 1 _ _ _ _ _ ct);pose (sl:=scope_of 1 _ _ _ _ _ cl).
 pose (A:=first 0 t);pose (b:=second 0 t);pose (I:=first 0 l);pose (v:=second 0 l).
 pose (qt:=shape_of 0 t);pose (ql:=shape_of 0 l).
 pose (ab:=first_limit _ _ _ _ _ _ ct);pose (bb:=second_limit _ _ _ _ _ _ ct).
 pose (ib:=first_limit _ _ _ _ _ _ cl);pose (vb:=second_limit _ _ _ _ _ _ cl).
 pose (dr:=transitive _ _ _ _ (m _ deg) (m _ room)).
 assert (frozen_leaf: (qt=universe \/ qt=index \/ qt=pi) ->
   derives J(result P j r (value 1 t)(value 1 l))).
 { intro allowed.
   eapply (base_case J P j r _ _ (frozen qt) [r;A;b;value 1 l] ctx);
   [reflexivity|unfold qt in allowed|-*;destruct (shape_of 0 t);try (exfalso;intuition discriminate);
     vm_compute;repeat first[left;reflexivity|right]|
   unfold qt,A,b,regs;cbn [project nth];rewrite physical;reflexivity|reflexivity|reflexivity|reflexivity|
   apply (grow_list _ _ _ _ (m _ room));exact (m _ deg,(ab,(bb,(field _ _ _ _ _ 1 sl,tt))))|
   exact(copy _ _ st)|exact(copy _ _ sl)]. }
 assert (unpaired: (qt=lambda \/ qt=app) -> qt<>ql -> derives J(result P j r (value 1 t)(value 1 l))).
 { intros active ne.
   assert (ok:valid(mismatch qt ql)).
   { destruct qt,ql;try (exfalso;intuition discriminate);vm_compute;repeat first[left;reflexivity|right]. }
   eapply (base_case J P j r _ _ (mismatch qt ql) [r;A;b;I;v] ctx);
   [reflexivity|exact ok|unfold qt,ql,A,b,I,v,regs;cbn [project nth];rewrite !physical;reflexivity|
    reflexivity|reflexivity|reflexivity|apply (grow_list _ _ _ _ (m _ room));exact(m _ deg,(ab,(bb,(ib,(vb,tt)))))|
    exact(copy _ _ st)|exact(copy _ _ sl)]. }
 destruct t as [var0 a i|q x y];[destruct var0;apply frozen_leaf;unfold qt;cbn;auto|destruct q;try solve [apply frozen_leaf;unfold qt;cbn;auto]].
 all:destruct l as [var0 a i|q u w];[destruct var0;apply unpaired;[unfold qt;cbn;auto|unfold qt,ql;discriminate|
   unfold qt;cbn;auto|unfold qt,ql;discriminate]|destruct q;try solve [apply unpaired;[unfold qt;cbn;auto|unfold qt,ql;discriminate]]].
 - pose (cs:=snd(snd ct));pose(ch:=snd(snd cl)).
   eapply binder;[exact ctx|exact dr|exact(copy _ _ (fst(snd ct)))|exact(copy _ _ cs)|
    exact(copy _ _ (fst(snd cl)))|exact(copy _ _ ch)|].
   exact(rec J f m _ y w cs ch (right_equality _ _ _ _ eqt (ArithmeticBinaryConstructors.second_bound J TLam x y))).
 - pose (src:=fst(snd ct));pose (arg:=snd(snd ct));pose (ms:=fst(snd cl));pose (ma:=snd(snd cl)).
   eapply application;[exact ctx|exact dr|apply (grow_list _ _ _ _ (m _ room));exact(ab,(bb,(ib,(vb,tt))))| |].
   + exact (rec J f m _ x u src ms (right_equality _ _ _ _ eqt (ArithmeticBinaryConstructors.first_bound J TApp x y))).
   + exact (rec J f m _ y w arg ma (right_equality _ _ _ _ eqt (ArithmeticBinaryConstructors.second_bound J TApp x y))).
Qed.
