(** Direct introduction of the fourteen-clause observer's bank and tree rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs ArithmeticRelativeHornSyntax.
From PTSrk.SelfConsistency Require Export ArithmeticRelativeHornConstruction ArithmeticBoundedQuantifierBlocks
 ArithmeticTermTowerBounds ArithmeticRelativeModelCarrier ArithmeticRawExponentBudget ArithmeticWitnessAssignments
 ArithmeticStructuralCallBounds ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax ArithmeticInductionSyntax.
From PTSrk.FiniteObservations Require Export ObservationProgram ObservationCases LookupSpine VariableCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation row V H := (fact H (Succ V)).
Local Abbreviation nilcode := (atom GEmpty).
Fixpoint fits G B (xs:list term):Type := match xs with nil=>unit |x::tail=>(derives G(Le x B)*fits G B tail)%type end.
Lemma field_at G B xs i (f:fits G B xs):derives G(Le (nth i xs Zero) B).
Proof. revert i;induction xs as [|x xs ih];intros [|i];cbn [nth];first[apply zero|exact(fst f)|exact(ih (snd f) i)]. Qed.
Definition room G V B := derives G(Le(iterate 500 B)V).
Local Ltac fixed G V B R m H model0 charge xs fields idx rc :=
 let v:=constr:(fun i=>nth i xs Zero) in
 eapply (ArithmeticRelativeHornConstruction.instance G ObservationProgram.program rc idx V R m H (Succ V) v);
 [reflexivity|exact model0|intros ix _;eapply transitive;[exact(field_at _ _ _ ix fields)|eapply transitive;[apply increasing|exact charge]]|
 apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;
 let hd:=eval cbv beta iota delta [rc ArithmeticRelativeHornSyntax.body ArithmeticHornProofs.head make] in (ArithmeticHornProofs.head (ArithmeticRelativeHornSyntax.body rc)) in
 eapply transitive;[exact(expression_bound hd G v B (fun i=>field_at G B xs i fields))|eapply transitive;[apply (height_monotone _ 500);vm_compute;lia|exact charge]]].
Local Ltac premises := cbn [values formulas map];rewrite ?predicate_inst;repeat first [assumption|apply eq_reflexivity|apply and_intro].
Section Table.
Variables (G:list formula)(V R m H B:term).
Hypotheses (M:derives G(ObservationProgram.model V R m H)) (space:room G V B).
Lemma nil_args a E u (fs:fits G B [a;E;u])
 : derives G(row V H Children[a;E;u;nilcode;nilcode]).
Proof.
 fixed G V B R m H M space [a;E;u] fs 4 args_nil.
 - apply eq_reflexivity.
 - apply eq_reflexivity.
Qed.
Lemma cons_args a E u q xs d ds (fs:fits G B [a;E;u;q;xs;d;ds])
 (r0:derives G(row V H Tree[a;E;u;q;d]))
 (r1:derives G(row V H Children[a;E;u;xs;ds]))
 : derives G(row V H Children[a;E;u;pair_term q xs;pair_term d ds]).
Proof.
 fixed G V B R m H M space [a;E;u;q;xs;d;ds] fs 5 args_cons.
 - change (derives G(values(predicate H (Succ V)) [invoke Tree[a;E;u;q;d];invoke Children[a;E;u;xs;ds]]));premises.
 - apply eq_reflexivity.
Qed.
Lemma nil_domain  (fs:fits G B [])
 : derives G(row V H Context[nilcode]).
Proof.
 fixed G V B R m H M space (@nil term) fs 12 domain_nil.
 - apply eq_reflexivity.
 - apply eq_reflexivity.
Qed.
Lemma cons_domain q xs (fs:fits G B [q;xs])
 (r0:derives G(row V H Scope[q]))
 (r1:derives G(row V H Context[xs]))
 : derives G(row V H Context[pair_term q xs]).
Proof.
 fixed G V B R m H M space [q;xs] fs 13 domain_cons.
 - change (derives G(values(predicate H (Succ V)) [invoke Scope[q];invoke Context[xs]]));premises.
 - apply eq_reflexivity.
Qed.
Lemma head_member q xs (fs:fits G B [q;xs])
 : derives G(row V H Maximum[pair_term q xs;q]).
Proof.
 fixed G V B R m H M space [q;xs] fs 8 member_first.
 - apply eq_reflexivity.
 - apply eq_reflexivity.
Qed.
Lemma tail_member x xs q (fs:fits G B [x;xs;q])
 (r0:derives G(row V H Maximum[xs;q]))
 : derives G(row V H Maximum[pair_term x xs;q]).
Proof.
 fixed G V B R m H M space [x;xs;q] fs 9 member_next.
 - change (derives G(values(predicate H (Succ V)) [invoke Maximum[xs;q]]));premises.
 - apply eq_reflexivity.
Qed.
Lemma lookup_at_zero xs E q (fs:fits G B [xs;E;q])
 (r0:derives G(row V H Maximum[xs;q]))
 : derives G(row V H Lookup[binary GExtend E xs;Zero;q]).
Proof.
 fixed G V B R m H M space [xs;E;q] fs 6 lookup_first.
 - change (derives G(values(predicate H (Succ V)) [invoke Maximum[xs;q]]));premises.
 - apply eq_reflexivity.
Qed.
Lemma variable a E j q i (fs:fits G B [a;E;j;q;i])
 (r0:derives G(row V H Lookup[E;i;q]))
 (r1:derives G(fact R m Natural[j;i]))
 : derives G(row V H Tree[a;E;unary TVar j;q;atom CVar]).
Proof.
 fixed G V B R m H M space [a;E;j;q;i] fs 1 var_rule.
 - change (derives G(values(predicate H (Succ V)) [invoke Lookup[E;i;q]]));premises.
 - change (derives G(values(predicate R m) [invoke Natural[j;i]]));premises.
Qed.
Lemma abstraction a E A b xs q d (fs:fits G B [a;E;A;b;xs;q;d])
 (r0:derives G(row V H Tree[a;binary GExtend E xs;b;q;d]))
 : derives G(row V H Tree[a;E;binary TLam A b;pair_term xs q;unary CAbstraction d]).
Proof.
 fixed G V B R m H M space [a;E;A;b;xs;q;d] fs 2 lam_rule.
 - change (derives G(values(predicate H (Succ V)) [invoke Tree[a;binary GExtend E xs;b;q;d]]));premises.
 - apply eq_reflexivity.
Qed.
Lemma application a E f u q xs df ds (fs:fits G B [a;E;f;u;q;xs;df;ds])
 (r0:derives G(row V H Context[xs]))
 (r1:derives G(row V H Tree[a;E;f;pair_term xs q;df]))
 (r2:derives G(row V H Children[a;E;u;xs;ds]))
 : derives G(row V H Tree[a;E;binary TApp f u;q;pair_term xs (pair_term df ds)]).
Proof.
 fixed G V B R m H M space [a;E;f;u;q;xs;df;ds] fs 3 app_rule.
 - change (derives G(values(predicate H (Succ V)) [invoke Context[xs];invoke Tree[a;E;f;pair_term xs q;df];invoke Children[a;E;u;xs;ds]]));premises.
 - apply eq_reflexivity.
Qed.
End Table.
Definition extends (G J:list formula) (f:nat->nat):=forall F,derives G F->derives J(rename_formula f F).
Definition under_binder G F:extends G (F::map shift_formula G) S.
Proof. intros B h;apply under;exact(renaming _ _ S h). Defined.
Definition under_block k G V F:extends G (F::ArithmeticBoundedQuantifierBlocks.context k V G) (fun i=>k+i).
Proof. intros B h;apply under;exact(ArithmeticBoundedQuantifierBlocks.push k V G B h). Defined.
Local Lemma same_input G T n:derives G(ArithmeticPositiveMonotonicity.included T T n).
Proof. apply all_intro,imp_intro,imp_intro,imp_intro,here. Qed.
Lemma copy G V W R m H T op xs (le:derives G(Le V W)) (small:derives G(ObservationProgram.model V R m H))
 (large:derives G(ObservationProgram.model W R m T)) (r:derives G(row V H op xs)):derives G(row W T op xs).
Proof.
 pose (inc:=ArithmeticRelativeModelCarrier.included_models _ ObservationProgram.program _ _ _ _ _ _ _ _ le
   (reflexive _ _) (same_input _ _ _) small large).
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ r)|apply successor_monotone;exact le]|].
 eapply ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity.use_included;[exact inc|exact(and_left _ _ _ r)|exact(and_right _ _ _ r)].
Qed.
Lemma within G V H op xs i (r:derives G(row V H op xs)):derives G(Le(nth i xs Zero)V).
Proof. apply ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ i r). Qed.
Ltac charge G B xs fs tpl :=
 let v:=constr:(fun i=>nth i xs Zero) in eapply transitive;
 [exact(expression_bound tpl G v B (fun i=>field_at _ _ _ i fs))|apply (height_monotone _ 500);vm_compute;lia].
