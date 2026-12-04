(** The traversal budget is additive in physical witness components. Each output
    bank has an elementary code bound even when two siblings share an accumulator. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export RowInduction.
From ObserverExpansion Require Export WalkProgram BankBounds.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticAdditionAssociativity
 ArithmeticTermTowerBounds ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticPairDeductions.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Definition raw (z:env) := fact (z 2) (Succ(z 4)).
Definition source (z:env) := fact (z 1) (Succ(z 0)).
Definition graph (z:env) tag k b q d xs ds ys es e:=ask (z 6)(z 5)(row tag k b q d xs ds ys es e).
Definition cap (z:env):=BankSyntax.limit (z 7).
Definition setup (z:env):=And (ArithmeticCheckerFacts.model (z 4)(z 2)(Succ(z 4)))
 (And (ObservationProgram.model (z 0)(z 2)(Succ(z 4))(z 1))
 (And (WalkProgram.model (z 5)(z 2)(z 4)(z 6))
 (And (Le (z 4)(z 7)) (And (Le (z 0)(z 7)) (Le (iterate 500 (iterate 500 (cap z))) (z 5)))))).
Definition start (z:env) i d xs ds := And (Le (Add i d) (z 7))
 (And (budget (z 7) i xs) (budget (z 7) i ds)).
Definition point z tag k b q d i xs ds ys es e:= And (budget (z 7) (Add i d) ys)
 (And (budget (z 7) (Add i d) es) (And (Le e (sq d)) (graph z tag k b q d xs ds ys es e))).
Definition result z tag k b q d i xs ds:=ArithmeticBoundedQuantifierBlocks.exists_block 3 (z 5)
 (point (CostProgram.act (fun j=>3+j) z) tag (up 3 k)(up 3 b)(up 3 q)(up 3 d)(up 3 i)(up 3 xs)(up 3 ds)
 (Var 2)(Var 1)(Var 0)).
Definition args z tag k u b y (a E:term) q d i xs ds:=Imp (raw z Substitute[k;u;b;y])
 (Imp (start z i d xs ds) (result z tag k b q d i xs ds)).
Definition task z tag a E y q d:=ArithmeticBoundedQuantifierBlocks.alls 6 (z 5)
 (args (CostProgram.act (fun j=>6+j) z) tag (Var 5)(Var 4)(Var 3)(up 6 y)(up 6 a)(up 6 E)(up 6 q)(up 6 d)
 (Var 2)(Var 1)(Var 0)).
Definition target tag:=task (fun i=>Var(5+i)) tag (Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Definition sub s (z:env) i:=subst_term s(z i).
Definition choose (fs:list term):env:=fun j=>nth j fs Zero.
Lemma point_sub z tag k b q d i xs ds ys es e s: subst_formula s(point z tag k b q d i xs ds ys es e)=
 point (sub s z) tag (subst_term s k)(subst_term s b)(subst_term s q)(subst_term s d)(subst_term s i)
 (subst_term s xs)(subst_term s ds)(subst_term s ys)(subst_term s es)(subst_term s e).
Proof. unfold point,graph,ask;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma point_ren z tag k b q d i xs ds ys es e f: rename_formula f(point z tag k b q d i xs ds ys es e)=
 point (CostProgram.act f z) tag (rn f k)(rn f b)(rn f q)(rn f d)(rn f i)(rn f xs)(rn f ds)(rn f ys)(rn f es)(rn f e).
Proof. unfold point,graph,ask;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma result_sub z tag k b q d i xs ds s:subst_formula s(result z tag k b q d i xs ds)=
 result (sub s z) tag (subst_term s k)(subst_term s b)(subst_term s q)(subst_term s d)(subst_term s i)(subst_term s xs)(subst_term s ds).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold point,graph,sub,CostProgram.act;fold (up 3);rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma result_ren z tag k b q d i xs ds f:rename_formula f(result z tag k b q d i xs ds)=
 result (CostProgram.act f z) tag (rn f k)(rn f b)(rn f q)(rn f d)(rn f i)(rn f xs)(rn f ds).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold point,graph,CostProgram.act;fold (up 3);rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma args_sub z tag k u b y a E q d i xs ds s:subst_formula s(args z tag k u b y a E q d i xs ds)=
 args (sub s z) tag (subst_term s k)(subst_term s u)(subst_term s b)(subst_term s y)(subst_term s a)(subst_term s E)
 (subst_term s q)(subst_term s d)(subst_term s i)(subst_term s xs)(subst_term s ds).
Proof. unfold args,raw,start;cbn [subst_formula];rewrite fact_subst,result_sub;reflexivity. Qed.
Lemma task_sub z tag a E y q d s:subst_formula s(task z tag a E y q d)=
 task (sub s z) tag (subst_term s a)(subst_term s E)(subst_term s y)(subst_term s q)(subst_term s d).
Proof. unfold task;rewrite ArithmeticUniversalBlocks.block_subst,args_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold args,start,raw,result,point,graph,CostProgram.act,sub;
 fold (up 6);rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_fields tag z a E y q d:RowInduction.result target tag z [a;E;y;q;d]=task z tag a E y q d.
Proof. unfold RowInduction.result,target;rewrite task_sub;reflexivity. Qed.
Lemma bounded_target tag:bounded(target tag).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold args,start,result,point,graph,ask;
 repeat first [apply fact_bounded|apply bounded_le|apply bounded_imp|apply bounded_and|apply ArithmeticBoundedQuantifierBlocks.exists_bounded].
Qed.
Ltac part n h:=lazymatch n with 0=>exact(and_left _ _ _ h)|S ?i=>let d:=constr:(and_right _ _ _ h) in part i d end.
Lemma save G z tag k b q d i xs ds ys es e
 (D:derives G(point z tag k b q d i xs ds ys es e)):derives G(result z tag k b q d i xs ds).
Proof. pose (F:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ D))).
 unfold result;eapply(ArithmeticWitnessAssignments.witnesses _ 3 _ _ (choose [e;es;ys])).
 - intros [|[|[|j]]] h;first [exact(Rows.within _ _ _ _ _ 8 F)|exact(Rows.within _ _ _ _ _ 7 F)|exact(Rows.within _ _ _ _ _ 6 F)|lia].
 - rewrite point_sub,!ArithmeticLocalAssignments.assign_up.
   unfold point,graph,sub,CostProgram.act;fold (up 3);rewrite !ArithmeticLocalAssignments.assign_up;exact D.
Qed.
Lemma use_result G z tag k b q d i xs ds Z (D:derives G(result z tag k b q d i xs ds))
 (use:forall J f ys es e,mv G J f->derives J(point (CostProgram.act f z) tag (rn f k)(rn f b)(rn f q)(rn f d)(rn f i)(rn f xs)(rn f ds)ys es e)->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D];apply(use _ _ (Var 2)(Var 1)(Var 0));
 [intros A H;apply under,ArithmeticBoundedQuantifierBlocks.push,H|apply here]. Qed.
