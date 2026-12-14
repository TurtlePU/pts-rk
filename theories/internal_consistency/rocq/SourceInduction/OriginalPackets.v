(** Completed source packets. The original code and every generated
    witness have literal Tree rows together in one original least model. *)
From SourceInduction Require Export Assembler.
From PTSrk.SelfConsistency Require Export ArithmeticModelCarrier ArithmeticOriginalModelExistence
 ArithmeticTypedVariable ArithmeticHornModelSubstitution ArithmeticArgumentPruning ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation tree V R x j := (fact R (Succ V) Tree [x;j]).
Definition capacity V := ArithmeticFiniteSetActions.capacity (Succ V).
Inductive kind := legal | typing | equality.
(** Slots 0..8 are depth, context, left subject, right subject, classifier,
    sort code, classifier proof, left typing proof and right typing proof. *)
Definition claim k (a:nat->term) := match k with
 | legal=>cj (a 0) (a 1)
 | typing=>tj (a 0) (a 1) (a 2) (a 4)
 | equality=>ej (a 0) (a 1) (a 2) (a 3) (a 4)
 end.
Definition formation V R (a:nat->term) := tree V R (a 6) (tj (a 0) (a 1) (a 4) (U (a 5))).
Definition extra k V R a := match k with
 | legal=>Eq Zero Zero
 | typing=>formation V R a
 | equality=>And (tree V R (a 7) (tj (a 0) (a 1) (a 2) (a 4)))
   (And (tree V R (a 8) (tj (a 0) (a 1) (a 3) (a 4))) (formation V R a))
 end.
Definition view k V R j a := And (Eq j (claim k a)) (extra k V R a).
Definition body cap c j (a:nat->term) := let V:=a 9 in let R:=a 10 in
 And (Le (capacity V) cap) (And (model V R (Succ V)) (And (tree V R c j)
 (Or (view legal V R j a) (Or (view typing V R j a) (view equality V R j a))))).
Definition completed cap c j := ArithmeticBoundedQuantifierBlocks.exists_block 11 cap
 (body (up 11 cap) (up 11 c) (up 11 j) Var).
Definition original := completed (Var 2) (Var 1) (Var 0).
Lemma claim_sub k a s : st s (claim k a)=claim k (fun n=>st s (a n)).
Proof. destruct k; reflexivity. Qed.
Lemma view_sub k V R j a s : subst_formula s (view k V R j a) =
 view k (st s V) (st s R) (st s j) (fun n=>st s (a n)).
Proof. destruct k; unfold view,extra,formation; cbn [subst_formula]; rewrite ?fact_subst; reflexivity. Qed.
Lemma body_sub cap c j a s : subst_formula s (body cap c j a)=
 body (st s cap) (st s c) (st s j) (fun n=>st s (a n)).
Proof. unfold body; cbn [subst_formula]; rewrite ArithmeticHornModelSubstitution.original_model_subst,fact_subst,!view_sub; reflexivity. Qed.
Lemma completed_sub cap c j s : subst_formula s (completed cap c j)=completed (st s cap) (st s c) (st s j).
Proof. unfold completed; rewrite ArithmeticGroundHornSyntax.block_subst,body_sub,!ArithmeticGroundHornSyntax.lifted_up; reflexivity. Qed.
Lemma actual cap c j : packet original cap c j = completed cap c j.
Proof. unfold packet,original; rewrite completed_sub; reflexivity. Qed.
Lemma small : bounded original.
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded. unfold body,view,extra,formation.
 repeat first [apply ArithmeticHornModelSubstitution.original_model_bounded|apply fact_bounded|
 apply bounded_and|apply bounded_or|constructor].
Qed.

Lemma intro_packet k G cap c j a (fits:forall n,n<11 -> derives G (Le (a n) cap))
 (space:derives G (Le (capacity (a 9)) cap)) (M:derives G (model (a 9) (a 10) (Succ (a 9))))
 (root:derives G (tree (a 9) (a 10) c j)) (tag:derives G (Eq j (claim k a)))
 (fields:derives G (extra k (a 9) (a 10) a)): derives G (completed cap c j).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses _ 11 _ _ a fits).
 rewrite body_sub,!ArithmeticLocalAssignments.assign_up.
 apply and_intro; [exact space|apply and_intro; [exact M|apply and_intro; [exact root|]]].
 destruct k; [apply or_left|apply or_right,or_left|apply or_right,or_right]; apply and_intro; assumption.
Qed.
Lemma open_packet G cap c j Z (P:derives G (completed cap c j))
 (use:forall J f,extends G J f -> forall a, (forall n,n<11->derives J (Le (a n) (rn f cap))) ->
 derives J (body (rn f cap) (rn f c) (rn f j) a) -> derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact P].
 apply (use _ _ (under_block 11 G cap _) Var); [intros n H; apply under,ArithmeticClauseAssignments.variable_bound,H|apply here].
Qed.

Definition terms d D t u A g reg left right V R n := nth n [d;D;t;u;A;g;reg;left;right;V;R] Zero.
Definition price k G V q out (step:6<=k) (fits:derives G (Le V q))
 (block:derives G (Le (ArithmeticTermTowerBounds.iterate k q) out)) : derives G (Le (capacity V) out).
Proof.
 eapply transitive; [|exact block]. eapply transitive; [|apply (ArithmeticTermTowerBounds.height_monotone 6 k step)].
 exact (ArithmeticTermTowerBounds.expression_bound (capacity (Var 0)) G (fun _=>V) q (fun _=>fits)).
Qed.
Definition within G V R c j n (row:derives G (tree V R c j)):
 derives G (Le (nth n [c;j] Zero) V) := ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ n row).
Ltac down H := first [exact H|apply reflexive|
  lazymatch type of H with derives _ (Le ?j _) =>
   lazymatch eval hnf in j with _ => idtac end;
   first [eapply transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact H]|
          eapply transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact H]] end].

(** Write once into a bounded copy of the original checker. The old table
    code itself need not fit in the output digit. *)
Lemma at_model G V Z (use:forall J f R,extends G J f -> derives J (Le R (capacity (rn f V))) ->
 derives J (model (rn f V) R (Succ (rn f V))) -> derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim; [apply (ArithmeticOriginalModelExistence.exists_model G V (Succ V))|].
 apply (use _ S (Var 0) (under_binder G _)); [eapply and_left|eapply and_right]; apply here.
Qed.
Lemma completed_ren cap c j f : rename_formula f (completed cap c j) = completed (rn f cap) (rn f c) (rn f j).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,completed_sub,!ArithmeticSubstitutionComposition.term_variables; reflexivity. Qed.

Lemma keep_context G V R cap c d D (M:derives G (model V R (Succ V)))
 (row:derives G (tree V R c (cj d D))) (room:derives G (Le (capacity V) cap)) (vc:derives G (Le V cap)):
 derives G (completed cap c (cj d D)).
Proof.
 eapply (at_model G V); intros J f S mv bound dest. rewrite completed_ren.
 moved mv row r. moved mv M m. pose proof (mv _ vc) as vcap. pose proof (mv _ room) as size.
 pose proof (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (reflexive _ _) m dest r) as copy.
 pose (a:=terms (rn f d) (rn f D) Zero Zero Zero Zero Zero Zero Zero (rn f V) S).
 eapply (intro_packet legal _ _ _ _ a); [|exact size|exact dest|exact copy|reflexivity || apply eq_reflexivity|apply eq_reflexivity].
 pose proof (transitive _ _ _ _ (within _ _ _ _ _ 1 copy) vcap) as label.
 change (derives J (Le (cj (rn f d) (rn f D)) (rn f cap))) in label.
 assert (fields:derives J (Le (pair_term (rn f d) (rn f D)) (rn f cap))).
 { eapply transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact label]. }
 intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] hn; try lia; cbn [a terms nth];
 first [apply zero|exact vcap|exact (transitive _ _ _ _ bound size)|down fields].
Qed.

Lemma context_builder k cl sh d D (shape:judgment sh=cj d D) (step:6<=k) : builder k original cl sh.
Proof.
 intros G V R c cs f q out input paid. rewrite actual,shape.
 pose proof (and_left _ _ _ input) as M; change (derives G (rename_formula f (model V R (Succ V)))) in M; rewrite model_rename in M.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ input))) as tree0.
 change (derives G (rename_formula f (tree V R c (judgment sh)))) in tree0; rewrite fact_rename,shape in tree0.
 pose proof (and_left _ _ _ paid) as fits. pose proof (and_left _ _ _ (and_right _ _ _ paid)) as block.
 change (derives G (completed out (rn f c) (cj (rn f d) (rn f D)))).
 eapply keep_context; [exact M|exact tree0|exact (price _ _ _ _ _ step fits block)|].
 eapply transitive; [exact fits|]. eapply transitive; [apply ArithmeticTermTowerBounds.increasing|exact block].
Qed.

Definition rest k := builders k original (skipn 2 ArithmeticCheckerRules.rules) (snd (snd all_layouts)).
Theorem with_context_rules k (step:6<=k) (others:rest k) : original_builders k original.
Proof. split; [eapply context_builder; [reflexivity|exact step]|split; [eapply context_builder; [reflexivity|exact step]|exact others]]. Qed.

Theorem complete_at k (step:6<=k) (others:rest k) G e c j p l i out (M:certificate G e)
 (A:derives G (frame e)) (F:derives G (source e c j)) (B:derives G (binary_row (e 0) (e 1) c p l))
 (I:derives G (Le (index k (e 6) l) i)) (H:derives G (Le i (e 2)))
 (O:derives G (Le out (e 3))) (D:derives G (ArithmeticBoundedDigits.digitF (e 5) (e 4) i out)):
 derives G (completed out c j).
Proof. rewrite <-actual; exact (assemble k original small (with_context_rules k step others) _ _ _ _ _ _ _ _ M A F B I H O D). Qed.
Print Assumptions open_packet.
Print Assumptions keep_context.
Print Assumptions complete_at.
