(** Assemble at Transfer's literal classifier. Only the two independent
    finite-table computations contribute a stage-dependent proof interior. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import RedexRanks AutomaticBound.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFirstOrder
 DirectRFunctionalSyntax DirectRFunctionalTranslation DirectRFunctionalFormulaLogic DirectRFunctionalSourceAxioms DirectRTheorem7.
From FiniteReflection Require Reading Diagram Specialize.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require Import GroundDegree GroundDegreeCases GroundDegreeContext
 GroundDegreeStock GroundDegreeArithmetic GroundDegreeSearch.
Import ListNotations Codes Foundations Structural NegativeLogic FirstOrder.
Unset Implicit Arguments.

Definition values (x y z:nat) := fin_match (Codes.numeral z)
 (fin_match (Codes.numeral y) (fin_match (Codes.numeral x) (fun i:Fin 0 => match i with end))).
Definition triple (A B:formula 3) : formula 0 := universal (universal (universal (implication A B))).
Definition feed {n} (f:Term nat n) k :=
 app (app f (lift_closed (Codes.numeral k))) (lift_closed (admitted_numeral k)).
Definition assembled (A B:formula 3) x y z (admission denial:closed_term) :=
 lam (sentence_translation (triple A B))
 (app (lift_closed denial) (app (feed (feed (feed V0 x) y) z) (lift_closed admission))).

Lemma feed_typed {m n} (G:Ctx nat n) (env:Fin m->Term nat n) body f k :
 Typed G f (translate_formula (universal body) env) ->
 Typed G (feed f k) (translate_formula body (fin_match (lift_closed (Codes.numeral k)) env)).
Proof.
 intro H; pose proof (tApp H (lift_closed_typed G _ _ (numeral_typed k))) as F.
 change (Typed G (app f (lift_closed (Codes.numeral k)))
   (subst (Arrow (GoodAt V0) (translate_formula body (extend env))) (lift_closed (Codes.numeral k)))) in F.
 rewrite subst_arrow,FunctionalFormulaLogic.formula_instance in F.
 eapply arrow_application; [exact F|].
 pose proof (lift_closed_typed G _ _ (admitted_numeral_typed k)) as gd.
 change (Typed G (lift_closed (admitted_numeral k)) (GoodAt (lift_closed (Codes.numeral k)))).
 unfold GoodAt in gd. rewrite lift_closed_zero in gd. exact gd.
Qed.

Lemma lifted_formula {m n} (p:formula m) (env:Fin m->closed_term) :
 @lift_closed n (translate_formula p env) = translate_formula p (fun i=>lift_closed (env i)).
Proof. unfold lift_closed; apply FunctionalTranslation.formula_rename. Qed.

Lemma aligned {n} x y z :
 forall i:Fin 3, @lift_closed n (values x y z i) =
 fin_match (lift_closed (Codes.numeral z))
   (fin_match (lift_closed (Codes.numeral y))
     (fin_match (lift_closed (Codes.numeral x)) (fun i:Fin 0=>match i with end))) i.
Proof. intro i; repeat match goal with i : Fin (S _) |- _ => dependent elimination i end; try reflexivity; match goal with i : Fin 0 |- _ => inversion i end. Qed.

Definition allowance (A B:formula 3) rows :=
 Nat.max rows (Nat.max 14 (Nat.max (S(level(triple A B))) (conservativeRank (sentence_translation(triple A B))))).

Lemma feed_bound {n} (G:Ctx nat n) f k T limit :
 @wf nat RankSorts n G -> 14<=limit -> Typed G (feed f k) T ->
 bounded G f limit -> bounded G (feed f k) limit.
Proof.
 intros wfG room typed head.
 destruct (app_inversion RankSorts _ _ _ typed) as (U & V & part & arg & eq).
 destruct (ground_families 0 k) as [num [good rest]].
 eapply application; [exact wfG|exact typed| |].
 - eapply application; [exact wfG|exact part|exact head|].
   eapply lifted; [exact wfG|apply numeral_typed|eapply relax; [exact room|exact (proj2 num)]].
 - eapply lifted; [exact wfG|apply admitted_numeral_typed|eapply relax; [exact room|exact (proj2 good)]].
Qed.

Theorem assembly (A B:formula 3) x y z admit deny rows
 (admission:Typed ε admit (translate_formula A (values x y z)))
 (denial:Typed ε deny (Neg (translate_formula B (values x y z))))
 (paidA:inside ε admit rows) (paidB:inside ε deny rows) :
 let t := assembled A B x y z admit deny in
 Typed ε t (sentence_translation (FunctionalSyntax.neg (triple A B))) /\
 bounded ε t (allowance A B rows).
Proof.
 set (C:=sentence_translation(triple A B)).
 set (G:=ε & C).
 set (env:=(fun i:Fin 0 => match i with end) : Fin 0 -> Term nat 1).
 set (v:=values x y z).
 set (fee:=allowance A B rows).
 assert (num:14<=fee) by (unfold fee,allowance; lia).
 assert (paid:rows<=fee) by (unfold fee,allowance; lia).
 assert (hC:Typed ε C (𝓤 (level(triple A B)))).
 { apply formation. intros i; inversion i. }
 assert (wfG:@wf nat RankSorts 1 G) by exact (wf_cons _ wf_empty hC).
 assert (head:Typed G V0 (translate_formula (triple A B) env)).
 { assert (env_type:shift C = translate_formula (triple A B) env).
   { rewrite <- (lift_closed_zero C), <- lift_closed_shift.
     unfold C,sentence_translation; rewrite lifted_formula.
     apply FunctionalTranslation.formula_ext; intros i; inversion i. }
   rewrite <-env_type. exact (tV G fzero). }
 pose proof (feed_typed G env _ _ x head) as first.
 pose proof (feed_typed G _ _ _ y first) as second.
 pose proof (feed_typed G _ _ _ z second) as third.
 set (e3:=fin_match (lift_closed (Codes.numeral z))
   (fin_match (lift_closed (Codes.numeral y)) (fin_match (lift_closed (Codes.numeral x)) env))).
 assert (image: forall P:formula 3, @lift_closed 1 (translate_formula P v) = translate_formula P e3).
 { intros P; rewrite lifted_formula. apply FunctionalTranslation.formula_ext, aligned. }
 change (Typed G (feed (feed (feed V0 x) y) z)
   (Arrow (translate_formula A e3) (translate_formula B e3))) in third.
 rewrite <- !image in third.
 pose proof (arrow_application G _ _ _ _ third (lift_closed_typed G _ _ admission)) as observed.
 pose proof (lift_closed_typed G _ _ denial) as no.
 unfold Neg in no. unfold lift_closed at 2 in no. rewrite rename_arrow,rename_lift_closed in no.
 pose proof (arrow_application G _ _ _ _ no observed) as body.
 assert (term:Typed ε (assembled A B x y z admit deny) (Neg C)).
 { exact (tLam hC body). }
 assert (finalsort:Typed ε (Neg C) (𝓤 (S(level(triple A B))))) by now apply neg_formation.
 assert (root:ranks ε (assembled A B x y z admit deny) fee).
 { intros r hr; replace r with (S(level(triple A B))); [unfold fee,allowance; lia|].
   eapply type_rank_unique; [constructor|exists (Neg C); exact (conj term finalsort)|exact hr]. }
 split; [exact term|]. split; [exact root|].
 split; [exact root|]. split.
 - eapply relax with (c:=conservativeRank C); [unfold fee,allowance,C; lia|exact (proj2 (fixed_bound _ _ hC))].
 - split.
   + assert (typedB:Typed ε (translate_formula B v) (𝓤 (level B))).
     { apply formation. intro i. rewrite <- (lift_closed_zero Domain).
       repeat match goal with i : Fin (S _) |- _ => dependent elimination i end; try apply numeral_typed; match goal with i : Fin 0 |- _ => inversion i end. }
     intros r hr. replace r with (S(level B)).
     * unfold fee,allowance; cbn [level triple]; unfold arrow_rank; lia.
     * eapply type_rank_unique; [exact wfG| |exact hr].
       exists (lift_closed (Neg (translate_formula B v))); split;
         [exact (lift_closed_typed G _ _ denial)|exact (lift_closed_typed G _ _ (neg_formation ε _ _ typedB))].
   + split.
     * eapply lifted; [exact wfG|exact denial|eapply relax; eassumption].
     * assert (hbound:bounded G V0 fee).
       { split; [|exact I]. intros q qr.
         replace q with (level(triple A B)); [unfold fee,allowance; lia|].
         eapply type_rank_unique; [exact wfG| |exact qr].
         exists (shift C). split; [exact (tV G fzero)|exact (weakening RankSorts _ _ C hC)]. }
       assert (a_inside:inside G (lift_closed admit) fee).
       { eapply lifted; [exact wfG|exact admission|eapply relax; eassumption]. }
       exact (proj2 (application G _ _ _ fee wfG observed
         (feed_bound G _ z _ fee wfG num third
           (feed_bound G _ y _ fee wfG num second
             (feed_bound G _ x _ fee wfG num first hbound))) a_inside)).
Qed.

Definition guard_body g : formula 3 := Reading.test
 (variable (fsucc (fsucc fzero))) (variable (fsucc fzero)) (variable fzero) zero g.
Definition query_body p : formula 3 := Reading.read
 (variable (fsucc (fsucc fzero))) (variable (fsucc fzero)) (variable fzero) zero p.
Definition source_values x y z := fin_match (@FunctionalSyntax.numeral 0 z)
 (fin_match (FunctionalSyntax.numeral y) (fin_match (FunctionalSyntax.numeral x) (fun i:Fin 0=>match i with end))).

Lemma closed_instance P x y z :
 translate_formula P (values x y z) =
 sentence_translation (FunctionalSyntax.fsubst (source_values x y z) P).
Proof.
 unfold sentence_translation. rewrite FunctionalTranslation.formula_source_subst.
 apply FunctionalTranslation.formula_ext; intro i.
 dependent elimination i as [fzero|fsucc i].
 - symmetry; exact (eq_trans (FunctionalSourceAxioms.numeral_translation _ z) (lift_closed_zero _)).
 - dependent elimination i as [fzero|fsucc i].
   + symmetry; exact (eq_trans (FunctionalSourceAxioms.numeral_translation _ y) (lift_closed_zero _)).
   + dependent elimination i as [fzero|fsucc i]; [|inversion i].
     symmetry; exact (eq_trans (FunctionalSourceAxioms.numeral_translation _ x) (lift_closed_zero _)).
Qed.

Definition top k := Diagram.D.top k.
Definition payload k L := Diagram.D.payload L (Diagram.T.truth k).
Definition bill b p rows := allowance (guard_body (Prefix.stage b)) (query_body p) rows.
Definition producer b p k L a d := assembled (guard_body (Prefix.stage b)) (query_body p)
 (top k) (Diagram.D.period L) (payload k L) a d.

Lemma at_stage b p k L a d rows
 (guard:Typed ε a (sentence_translation (Diagram.row_test k L (Prefix.stage b) 0 zero)))
 (reject:Typed ε d (sentence_translation (FunctionalSyntax.neg (Diagram.row_read k L p 0 zero))))
 (ga:inside ε a rows) (rd:inside ε d rows) :
 let result:=producer b p k L a d in
 Typed ε result (GroundDegreeSearch.classifier b p) /\ bounded ε result (bill b p rows).
Proof.
 apply assembly; auto.
 - rewrite closed_instance; unfold guard_body. rewrite Reading.test_sub. exact guard.
 - rewrite closed_instance; unfold query_body. rewrite Reading.read_sub. exact reject.
Qed.

(* These witnesses come from the two independent finite computations on the
   actual truth table. There is no input derivation at the final classifier. *)
Definition guard_witness b p k :=
 let g:=Prefix.stage b in let L:=Specialize.size k g p in
 DirectRTheorem7.Theorem7.effective_deduction _
   (Diagram.admission k L g (Prefix.genuine b) 0 0 0 [] (Nat.le_max_l _ _) ltac:(cbn;lia)).
Definition negative_witness b p k (bad:~Diagram.T.den k 0 p) :=
 let L:=Specialize.size k (Prefix.stage b) p in
 DirectRTheorem7.Theorem7.effective_deduction _
   (proj2 (Diagram.report k L p 0 0 0 [] (Nat.le_max_r _ _) ltac:(cbn;lia)) bad).
Theorem finite_counterdiagram b p k (bad:~Diagram.T.den k 0 p) :
 let L:=Specialize.size k (Prefix.stage b) p in
 let a:=proj1_sig (guard_witness b p k) in
 let d:=proj1_sig (negative_witness b p k bad) in
 let result:=producer b p k L a d in
 let rows:=Nat.max (conservativeRank a) (conservativeRank d) in
 Typed ε result (GroundDegreeSearch.classifier b p) /\ bounded ε result (bill b p rows).
Proof.
 cbv zeta. apply at_stage; [apply proj2_sig|apply proj2_sig| |].
 - eapply relax; [apply Nat.le_max_l|exact (proj2 (fixed_bound _ _ (proj2_sig (guard_witness b p k))))].
 - eapply relax; [apply Nat.le_max_r|exact (proj2 (fixed_bound _ _ (proj2_sig (negative_witness b p k bad))))].
Qed.

Print Assumptions at_stage.
Print Assumptions finite_counterdiagram.
