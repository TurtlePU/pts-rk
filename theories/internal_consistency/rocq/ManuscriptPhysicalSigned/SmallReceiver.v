(** Recover exactly the source bank expected by Receiver.at_receiver when
    the local depth and proof fit before the incoming digit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticSourceStageSelection.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptSignedSubstitution Require Receiver Allocate Fold Receipt Window.
From ManuscriptPhysicalSigned Require Recovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)). Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Lemma joint G U V P Z(use:forall J f,moves G J f->forall K,derives J(six(rn f V)K(rn f U)(rn f P))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact(TypingProgram.build G V P(Succ U))|].
 match goal with |-derives (?F::?I) _=>exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G F)(Var 0)(and_right _ _ _(here I F)))end. Qed.
Lemma pair G U V Z
 (use:forall J f,moves G J f->forall P K,derives J(raw(rn f U)P)->derives J(six(rn f V)K(rn f U)P)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply(Allocate.original G U);intros J f mv P orig.
 eapply(joint J(rn f U)(rn f V)P);intros K g next T new.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ mv next).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(next _ orig)as m;unfold Scopes.raw in m;rewrite model_rename in m;cbn[rename_term]in m.
 rewrite !ArithmeticEquality.rename_term_comp in m,new;rewrite (ArithmeticEquality.rename_term_comp U g f)in new;exact(use _ _ both _ _ m new).
Qed.
Lemma bank G b O H W R n d s t B v Z (src:derives G(raw W R))(source:derives G(six O H W R))
 (row:derives G(fact H(Succ O)(Fold.opcode_of b)[n;d;s;t]))(physical:derives G(Le(Add n d)B))
 (fits:derives G(Le(it 189 B)v))
 (use:forall J f,moves G J f->forall U P V K,derives J(raw U P)->derives J(six V K U P)->
 derives J(Le U(rn f v))->derives J(Le V(rn f v))->derives J(fact K(Succ V)(Fold.opcode_of b)[rn f n;rn f d;rn f s;rn f t])->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(pair G(it 153 B)(it 189 B));intros J f both P K m new.
 rewrite ArithmeticTermTowerBounds.iterate_rename in m;rewrite (ArithmeticTermTowerBounds.iterate_rename 153 B f),(ArithmeticTermTowerBounds.iterate_rename 189 B f)in new.
 pose proof(both _ src)as old;rewrite model_rename in old.
 pose proof(both _ source)as six0;rewrite model_ren in six0.
 pose proof(both _ row)as prev;rewrite fact_rename in prev.
 pose proof(both _ physical)as guard;pose proof(both _ fits)as room;cbn[rename_formula]in room;rewrite ArithmeticTermTowerBounds.iterate_rename in room.
 eapply(use _ _ both _ _ _ _ m new).
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 153 189 ltac:(lia))|exact room].
 - exact room.
 - eapply Recovery.copy;[exact old|exact six0|exact m|exact new|apply reflexive|apply ArithmeticTermTowerBounds.increasing|
 apply or_right,reflexive|exact guard|exact prev].
Qed.
Theorem at_receiver G b v O H W R P U V K Wz Rz Wl Rl Wr Rr n k z d s t x y B
 (orig:derives G(raw W R))(source:derives G(six O H W R))(dst:derives G(raw U P))(joint:derives G(six V K U P))
 (phys:derives G(Le(Add(Succ n)d)B))(fits:derives G(Le(it 189 B)v))(operand:derives G(Le z v))
 (rw:derives G(Le(it 1280 v)U))(tv:derives G(Le(it 1536 v)V))
 (mz:derives G(raw Wz Rz))(ml:derives G(raw Wl Rl))(mr:derives G(raw Wr Rr))(kn:derives G(Le k n))
 (sc:derives G(fact Rz(Succ Wz)Scope[n;z]))(old:derives G(fact H(Succ O)(Fold.opcode_of b)[Succ n;d;s;t]))
 (left:derives G(fact Rl(Succ Wl)Substitute[k;z;s;x]))(right:derives G(fact Rr(Succ Wr)Substitute[k;z;t;y])):
 derives G(Receipt.packet b(it 1120 v)(Window.leaves v)V K n d x y).
Proof.
 eapply(bank G b O H W R(Succ n)d s t B v _ orig source old phys fits).
 intros J f mv W0 R0 O0 H0 raw0 six0 wr sr signed;rewrite Receipt.packet_ren.
 unfold Window.leaves,Window.calls,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_rename.
 eapply(Receiver.at_receiver J b(rn f v)O0 H0 W0 R0(rn f U)(rn f P)(rn f V)(rn f K)(rn f Wz)(rn f Rz)(rn f Wl)(rn f Rl)(rn f Wr)(rn f Rr)
 (rn f n)(rn f k)(rn f z)(rn f d)(rn f s)(rn f t)(rn f x)(rn f y)raw0 six0).
 Local Ltac carry mv h:=let t:=fresh in pose proof(mv _ h)as t;rewrite ?model_rename,?model_ren,?fact_rename in t;
 cbn[rename_formula]in t;rewrite ?ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 all:first[exact sr|exact wr|exact signed|carry mv dst|carry mv joint|carry mv operand|carry mv rw|carry mv tv|carry mv mz|carry mv ml|carry mv mr|carry mv kn|carry mv sc|carry mv left|carry mv right].
Qed.
Print Assumptions at_receiver.
