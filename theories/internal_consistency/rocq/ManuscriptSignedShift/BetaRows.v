(** Recover the shifted beta substitution from its source graph and the
    original shifts of the argument, body and contractum. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticSubstitutionCommutation
 ArithmeticCallArguments.
From ManuscriptSignedShift Require Export ScopedShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Theorem shifted_substitution G a n k u b y u' b' y' (F:derives G(setup a))
 (old:derives G(sub(a 2)(a 3)u b y))
 (arg:derives G(scope(a 6)(a 7)(Succ n)u'))(body:derives G(scope(a 6)(a 7)(Succ(Succ n))b'))
 (sg:derives G(graph(a 6)(a 7)k u u'))(bg:derives G(graph(a 6)(a 7)(Succ k)b b'))
 (vg:derives G(graph(a 6)(a 7)k y y')):derives G(sub(a 8)(a 9)u' b' y').
Proof.
 pose(move:=fun op xs d=>copy G (a 6)(a 7)(a 8)(a 9)op xs (target_larger _ _ F)(shift_raw _ _ F)(target_raw _ _ F)d).
 pose(os:=copy G (a 2)(a 3)(a 8)(a 9)Substitute _ (old_final _ _ F)(source_raw _ _ F)(target_raw _ _ F)old).
 pose(ag:=move Shift _ sg);pose(bv:=move Shift _ bg);pose(vg':=move Shift _ vg).
 assert(M:derives G(model(a 8)(a 9)(Succ(a 8))))by(exact(target_raw _ _ F)).
 eapply ex_elim;[exact(ArithmeticExistingRawSubstitution.construct G (a 6)(a 7)(a 8)(a 9)(Succ n)Zero u' b'
  (shift_raw _ _ F)M (sub_room _ _ F)arg body (zero _ _))|].
 match goal with |-derives (?A::?J) _=>pose(m:=fun B(d:derives G B)=>under J A _ (renaming _ _ S d));pose(H:=and_right _ _ _ (here J A)) end.
 unfold shift_formula,sub,raw;rewrite fact_rename;cbn [map rename_term].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |exact H].
 pose proof(m _ M)as mm;rewrite model_rename in mm.
 pose proof(m _ os)as os0;pose proof(m _ ag)as ag0;pose proof(m _ bv)as bv0;pose proof(m _ vg')as vg0.
 unfold raw in os0,ag0,bv0,vg0;rewrite fact_rename in os0,ag0,bv0,vg0.
 exact(symmetry _ _ _ (ArithmeticSubstitutionCommutation.shift_substitute _ _ _ Zero(rn S k)(rn S u)(rn S u')(rn S b)(rn S y)(rn S y')(rn S b')(Var 0)
 mm (zero _ _) os0 vg0 ag0 bv0 H)).
Qed.
Print Assumptions shifted_substitution.
