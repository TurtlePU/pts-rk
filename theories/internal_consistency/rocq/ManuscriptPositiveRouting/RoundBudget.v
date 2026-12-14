(** The fixed support formula made available inside the local hit service
    records the old digit and the literal widths used on the stored edge. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveRouting Require Import Settings Recursion.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptRoundPropagation Require Bank Actions Room Payload.
From ManuscriptPassRounds Require RoundTransition.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticFormulaActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Definition parameters (b:env) H k old w SR PH v:env:=fun i=>nth i
 [b 6;b 7;b 0;b 1;k;H;b 2;b 3;b 4;b 5;old 0;old 1;old 2;old 3;old 4;old 5;Resources.store w;PH;Resources.service w;SR;v;w]Zero.
Definition funding (e:env):=And(Eq(e 2)(Room.raw(e 20)))(And(Eq(e 6)(Room.six(e 20)))(And(Eq(e 8)(Room.marks(e 20)))
 (And(Eq(e 0)(Room.marks(e 20)))(And(Le(e 10)(e 20))(And(Le(e 12)(e 20))(And(Le(e 14)(e 20))
 (And(Le(e 21)(e 20))(And(Eq(e 16)(Resources.store(e 21)))(Eq(e 18)(Resources.service(e 21))))))))))).
Lemma fund_sub e:subst_formula e(funding Var)=funding e.
Proof. unfold funding,Room.raw,Room.six,Room.marks;cbn [subst_formula];rewrite !ArithmeticTermTowerBounds.iterate_subst,Resources.store_sub,Resources.service_sub;reflexivity. Qed.
Lemma funded G b H k old w SR PH v(M:derives G(Actions.fixed v b))(O:derives G(Payload.fits old v))(W:derives G(Le w v)):
 derives G(subst_formula(parameters b H k old w SR PH v)(funding Var)).
Proof.
 rewrite fund_sub;repeat apply and_intro;first[exact(L _ _ _ M)|exact(L _ _ _(R _ _ _ M))|exact(L _ _ _(R _ _ _(R _ _ _ M)))|
 exact(R _ _ _(R _ _ _(R _ _ _ M)))|exact(L _ _ _ O)|exact(L _ _ _(R _ _ _ O))|exact(L _ _ _(R _ _ _(R _ _ _ O)))|exact W|apply eq_reflexivity].
Qed.
Lemma old_digit G v b (M:derives G(Actions.fixed v b)):derives G(Le v(b 0)).
Proof. eapply right_equality;[apply symmetry;exact(L _ _ _ M)|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma head_range G p v b H q k s h x y c (P:Actions.prior G p v q k s h x y c)(M:derives G(Actions.local p v b H q k s h x y c)):
 derives G(And(Le(Succ k)(p 5))(Le(p 5)(b 0))).
Proof.
 destruct P as [old mm fit ev w wr sr ph covered raw sc labels actual].
 apply and_intro;[exact(L _ _ _(R _ _ _(R _ _ _(R _ _ _(R _ _ _ M)))))|].
 eapply transitive;[exact(Workspace.field _ _ _ _ _ 2(R _ _ _ ev))|eapply transitive;[exact(R _ _ _(R _ _ _(R _ _ _ fit)))|
 exact(old_digit _ _ _ (L _ _ _ M))]].
Qed.
Lemma setup G (b:env) H k old w SR PH v z
 (fixed:derives G(Actions.fixed v b))(rem:derives G(And(Le(Succ k)z)(Le z(b 0))))
 (oldm:derives G(Bank.models old))(fit:derives G(Payload.fits old v))(covered:derives G(Le w v))
 (physical:derives G(Allocation.installed w SR PH))(dest:derives G(Bank.models b))
 (pass:derives G(DegreeProgram.table(b 0)(b 0)(b 1)H)):
 derives G(models(parameters b H k old w SR PH v)).
Proof.
 pose(rawEq:=L _ _ _ fixed);pose(sixEq:=L _ _ _(R _ _ _ fixed));pose(markEq:=L _ _ _(R _ _ _(R _ _ _ fixed)));
 pose(capEq:=R _ _ _(R _ _ _(R _ _ _ fixed))).
 assert(small:derives G(Le(b 0)(Room.raw v)))by(eapply right_equality;[exact rawEq|apply reflexive]).
 assert(paid:derives G(Le(Workspace.price(b 0))(b 6))).
 { eapply right_equality;[apply symmetry;exact capEq|].
   eapply transitive;[exact(ArithmeticTermTowerBounds.monotone 256 _ _ _ small)|].
   rewrite Room.raw_to_six;apply ArithmeticTermTowerBounds.height_monotone;lia. }
 assert(oldTV:derives G(Le v(b 2)))by(eapply right_equality;[apply symmetry;exact sixEq|apply ArithmeticTermTowerBounds.increasing]).
 assert(oldLV:derives G(Le v(b 4)))by(eapply right_equality;[apply symmetry;exact markEq|apply ArithmeticTermTowerBounds.increasing]).
 assert(store:derives G(Le(Resources.store w)(b 0)))by(eapply right_equality;[apply symmetry;exact rawEq|apply Room.raw_fund,covered]).
 apply and_intro.
 - apply and_intro.
   + apply and_intro;[exact(R _ _ _(R _ _ _(R _ _ _ dest)))|apply and_intro;[exact(L _ _ _ dest)|apply and_intro;[|exact paid]]].
     eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(L _ _ _ rem)|exact(R _ _ _ rem)].
   + apply and_intro;[exact pass|apply and_intro;[exact(L _ _ _(R _ _ _ dest))|apply and_intro;[exact(L _ _ _(R _ _ _(R _ _ _ dest)))|apply and_intro]]].
     * eapply left_equality;[apply symmetry;exact sixEq|eapply right_equality;[apply symmetry;exact capEq|apply ArithmeticTermTowerBounds.height_monotone;lia]].
     * eapply left_equality;[apply symmetry;exact markEq|eapply right_equality;[apply symmetry;exact capEq|apply reflexive]].
 - apply and_intro.
   + apply and_intro;[exact(L _ _ _ oldm)|apply and_intro;[exact(L _ _ _(R _ _ _ oldm))|
     apply and_intro;[exact(L _ _ _(R _ _ _(R _ _ _ oldm)))|exact physical]]].
   + repeat apply and_intro.
     * exact(transitive _ _ _ _ (L _ _ _ fit)(old_digit _ _ _ fixed)).
     * exact(transitive _ _ _ _ (L _ _ _(R _ _ _ fit))oldTV).
     * exact(transitive _ _ _ _ (L _ _ _(R _ _ _(R _ _ _ fit)))oldLV).
     * exact store.
     * exact(transitive _ _ _ _(Resources.pass_room _ _)store).
Qed.
