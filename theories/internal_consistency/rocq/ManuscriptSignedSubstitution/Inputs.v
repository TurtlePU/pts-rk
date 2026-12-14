(** Recover the two *given* original substitutions at the compact donor.
    The two raw rows and the replacement scope may come from different tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCrossModel ArithmeticCallArguments ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticCallBounds.
From ManuscriptObservationCost Require Payment.
From ManuscriptSignedSubstitution Require Export Logical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Lemma copy_cut G e W R n k z s x(F:derives G(setup e))(M:derives G(raw W R))(A:derives G(active e n k z))
 (scoped:derives G(sc(e 4)(e 5)(Succ n)s))(supplied:derives G(fact R(Succ W)Substitute[k;z;s;x])):derives G(cut e k z s x).
Proof. eapply(compute _ _ _ _ _ _ _ F A scoped);intros J f mv y local.
 pose proof(mv _ M)as raw0;unfold raw in raw0;rewrite model_rename in raw0.
 pose proof(mv _ (get _ _ cuts F))as raw1;change(derives J(rename_formula f(raw(e 6)(e 7))))in raw1;unfold raw in raw1;rewrite model_rename in raw1.
 pose proof(mv _ supplied)as row;rewrite fact_rename in row.
 pose(eq:=ArithmeticSubstitutionCrossModel.unique J _ _ _ _ (rn f k)(rn f z)(rn f s)y(rn f x)raw1 raw0 local row).
 unfold cut;rewrite fact_rename;eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact local].
Qed.
Theorem prepare G e b Wz Rz Wl Rl Wr Rr n k z d s t x y
 (F:derives G(setup e))(old:derives G(fact(e 1)(Succ(e 0))(opcode_of b)[Succ n;d;s;t]))
 (input:derives G(raw Wz Rz))(left_model:derives G(raw Wl Rl))(right_model:derives G(raw Wr Rr))
 (kn:derives G(Le k n))(scope:derives G(sc Wz Rz n z))(size:derives G(Le z(e 16)))
 (L:derives G(fact Rl(Succ Wl)Substitute[k;z;s;x]))(R:derives G(fact Rr(Succ Wr)Substitute[k;z;t;y])):
 derives G(And(active e n k z)(And(cut e k z s x)(cut e k z t y))).
Proof.
 pose(depth:=Payment.within _ _ _ _ _ 0 old).
 pose(budget:=fun q=>transitive G _ _ _ size(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right G(e 16)q)(ArithmeticTermTowerBounds.increasing 2 _ _))).
 pose(zs:=recover G e n z Wz Rz F input(bound_depth _ _ _ (successor_right _ _ _(ArithmeticCallBounds.forget_successor _ _ _ depth)))
   (budget(Succ(e 0)))scope).
 assert(A:derives G(active e n k z))by exact(and_intro _ _ _ kn(and_intro _ _ _ zs(budget n))).
 pose(endpoints:=Scopes.from_row G e b (Succ n)d s t(get _ _ six0 F)(get _ _ Frame.old F)old).
 apply and_intro;[exact A|apply and_intro].
 - exact(copy_cut _ _ _ _ _ _ _ _ _ F left_model A(and_left _ _ _ endpoints)L).
 - exact(copy_cut _ _ _ _ _ _ _ _ _ F right_model A(and_right _ _ _ endpoints)R).
Qed.
Print Assumptions prepare.
