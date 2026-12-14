(** An environment extension takes two pairing layers. A single depth
    increment buys both. The remaining witness decreases at every call,
    so even arbitrarily deep stacks fit a fixed elementary envelope. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Import BankBounds.
From ManuscriptObservationCost Require RowInduction Views.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCallEnvelope ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticDiscreteOrder ArithmeticBinaryConstructors ArithmeticUniversalBlocks ArithmeticLocalAssignments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sh:=shift_term.
Definition tab (e:nat->term):=And(ObservationProgram.model(e 0)(e 2)(e 3)(e 1))
 (And(ObservationProgram.model(e 4)(e 2)(e 3)(e 5))(And(Le(e 3)(e 6))(Le(ArithmeticTermTowerBounds.iterate 500(limit(e 6)))(e 4)))).
Definition points B i (xs:list term):=fold_right (fun x rest=>And(budget B i x)rest)(Eq Zero Zero) xs.
Definition permit B i d xs:=And(Le(Add i d)B)(points B i xs).
Definition branch (b:bool) (e:nat->term) (xs:list term) d:=BAll(e 6)
 (Imp(permit(sh(e 6))(Var 0)(sh d)(map sh xs))(fact(sh(e 5))(Succ(sh(e 4)))(Views.op false b)(map sh xs))).
Definition query (b:bool):=branch b (fun k=>Var(5+k)) [Var 0;Var 1;Var 2;Var 3;Var 4](Var 4).
Lemma tab_sub e:subst_formula e(tab Var)=tab e.
Proof. unfold tab;cbn[subst_formula];unfold ObservationProgram.model;rewrite !ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution.relative_operator_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma tab_ren e f:rename_formula f(tab e)=tab(fun i=>rn f(e i)).
Proof. unfold tab;cbn[rename_formula];rewrite !ArgumentSelection.model_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma points_sub B i xs s:subst_formula s(points B i xs)=points(st s B)(st s i)(map(st s)xs).
Proof. induction xs as [|x xs IH];[reflexivity|change (And (subst_formula s(budget B i x))(subst_formula s(points B i xs))=And (budget(st s B)(st s i)(st s x))(points(st s B)(st s i)(map(st s)xs)));rewrite IH;reflexivity]. Qed.
Lemma points_ren B i xs f:rename_formula f(points B i xs)=points(rn f B)(rn f i)(map(rn f)xs).
Proof. induction xs as [|x xs IH];[reflexivity|change (And (rename_formula f(budget B i x))(rename_formula f(points B i xs))=And (budget(rn f B)(rn f i)(rn f x))(points(rn f B)(rn f i)(map(rn f)xs)));rewrite IH;reflexivity]. Qed.
Lemma branch_sub b e a E t q d s:subst_formula s(branch b e [a;E;t;q;d] d)=
 branch b (fun i=>st s(e i))[st s a;st s E;st s t;st s q;st s d](st s d).
Proof. unfold branch,BAll,permit;cbn[subst_formula];rewrite points_sub,fact_subst;cbn[map st];rewrite !ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma branch_ren b e a E t q d f:rename_formula f(branch b e [a;E;t;q;d] d)=
 branch b (fun i=>rn f(e i))[rn f a;rn f E;rn f t;rn f q;rn f d](rn f d).
Proof. unfold branch,BAll,permit;cbn[rename_formula];rewrite points_ren,fact_rename;cbn[map rn];rewrite !ArithmeticFormulaActions.ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma at_fields b e a E t q d:RowInduction.result query b e [a;E;t;q;d]=branch b e [a;E;t;q;d] d.
Proof. unfold RowInduction.result,query;rewrite branch_sub;reflexivity. Qed.
Lemma small b:bounded(query b).
Proof. unfold query,branch;apply bounded_all,bounded_imp;[unfold permit,points;cbn[map fold_right];repeat first[apply bounded_and|apply bounded_le|apply bounded_eq]|apply fact_bounded]. Qed.
Lemma read G b e a E t q d i (h:derives G(branch b e [a;E;t;q;d]d))(pay:derives G(permit(e 6)i d [a;E;t;q;d])):
 derives G(fact(e 5)(Succ(e 4))(Views.op false b)[a;E;t;q;d]).
Proof.
 pose proof(all_elim _ _ i h) as s;unfold inst,permit in s;cbn[subst_formula] in s;rewrite points_sub,fact_subst in s;
 cbn[map st replace_zero] in s;rewrite !instantiate_shift_term in s.
 eapply imp_elim;[eapply imp_elim;[exact s|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(and_left _ _ _ pay)]]|exact pay].
Qed.
Lemma lower G B i x y (le:derives G(Le x y))(P:derives G(budget B i y)):derives G(budget B i x).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,le|exact P]. Qed.
Lemma raise G B i x (P:derives G(budget B i x)):derives G(budget B(Succ i)x).
Proof. eapply lift;[apply successor_right,reflexive|exact P]. Qed.
Lemma frame G B i E xs (L:derives G(budget B i E))(R:derives G(budget B i xs)):derives G(budget B(Succ i)(binary GExtend E xs)).
Proof.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticRawExponentBudget.binary_step|]. apply ArithmeticPairEnvelope.pair_envelope.
 - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|apply constant].
 - apply ArithmeticPairEnvelope.pair_envelope;assumption.
Qed.
Lemma descend G i d c B (paid:derives G(Le(Add i d)B))(lt:derives G(Le(Succ c)d)):derives G(Le(Add(Succ i)c)B).
Proof.
 eapply transitive;[|exact paid]. eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone,lt].
Qed.
Lemma fit G B i d x (P:derives G(Le(Add i d)B))(X:derives G(budget B i x)):derives G(Le x(limit B)).
Proof. eapply fits_limit;[apply successor_right;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact P]|exact X]. Qed.
