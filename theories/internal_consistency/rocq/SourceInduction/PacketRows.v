(** Read completed typing and equality nodes into a common checker. Original
    typing supplies both copies of a repeated endpoint. *)
From SourceInduction Require Export OriginalPackets.
From PTSrk.SelfConsistency Require Export ArithmeticSourceJudgmentFields ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation tree V R x j := (fact R (Succ V) Tree [x;j]).
Local Abbreviation U := (unary TSort).
Definition label (signed:bool) d D t u A := if signed then ej d D t u A else tj d D t A.
Definition right_term (signed:bool) (t u:term) := if signed then u else t.
Definition rows V R d D t u A g reg left right := And (tree V R left (tj d D t A))
 (And (tree V R right (tj d D u A)) (tree V R reg (tj d D A (U g)))).
Definition decoded V R d D t u A := ArithmeticBoundedQuantifierBlocks.exists_block 4 V
 (rows (up 4 V) (up 4 R) (up 4 d) (up 4 D) (up 4 t) (up 4 u) (up 4 A) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma rows_sub V R d D t u A g r x y s : subst_formula s (rows V R d D t u A g r x y) =
 rows (subst_term s V) (subst_term s R) (subst_term s d) (subst_term s D) (subst_term s t) (subst_term s u)
  (subst_term s A) (subst_term s g) (subst_term s r) (subst_term s x) (subst_term s y).
Proof. unfold rows; cbn [subst_formula]; rewrite !fact_subst; reflexivity. Qed.
Lemma decoded_sub V R d D t u A s : subst_formula s (decoded V R d D t u A)=
 decoded (subst_term s V) (subst_term s R) (subst_term s d) (subst_term s D) (subst_term s t) (subst_term s u) (subst_term s A).
Proof. unfold decoded; rewrite ArithmeticGroundHornSyntax.block_subst,rows_sub,!ArithmeticGroundHornSyntax.lifted_up; reflexivity. Qed.
Lemma decoded_ren V R d D t u A f : rename_formula f (decoded V R d D t u A)=
 decoded (rn f V) (rn f R) (rn f d) (rn f D) (rn f t) (rn f u) (rn f A).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,decoded_sub,!ArithmeticSubstitutionComposition.term_variables; reflexivity. Qed.

Ltac component h :=
 first [exact h|
 lazymatch type of h with derives ?G (Le (pair_term ?a ?b) ?V) =>
 first [let l:=constr:(transitive G a _ V (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.left_bound G a b)) h) in component l|
        let r:=constr:(transitive G b _ V (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound G a b)) h) in component r] end].
Ltac in_label row :=
 let h:=fresh in pose proof (within _ _ _ _ _ 1 row) as h; cbn [nth] in h; unfold tj,ej,cj,unary in h; component h.

Lemma emit G V R d D t u A g r x y (L:derives G (tree V R x (tj d D t A)))
 (H:derives G (tree V R y (tj d D u A))) (F:derives G (tree V R r (tj d D A (U g)))) :
 derives G (decoded V R d D t u A).
Proof.
 pose (a:=fun n:nat=> match n with 0=>y|1=>x|2=>r|_=>g end).
 eapply (ArithmeticWitnessAssignments.witnesses _ 4 V _ a).
 - intros [|[|[|n]]] _; unfold a; first [exact (within _ _ _ _ _ 0 H)|exact (within _ _ _ _ _ 0 L)|
   exact (within _ _ _ _ _ 0 F)|in_label F].
 - rewrite rows_sub,!ArithmeticLocalAssignments.assign_up. apply and_intro; [exact L|apply and_intro; assumption].
Qed.

Lemma transport_typing G V R x d D t A d' D' t' A'
 (row:derives G (tree V R x (tj d' D' t' A')))
 (hd:derives G (Eq d d')) (hD:derives G (Eq D D')) (ht:derives G (Eq t t')) (hA:derives G (Eq A A')):
 derives G (tree V R x (tj d D t A)).
Proof. eapply ArithmeticFactTransport.transport; [|exact row].
 split; [apply eq_reflexivity|split; [apply symmetry,ArithmeticTypedSourceApplicationRules.tj_equal; assumption|exact tt]].
Qed.

Ltac top_h := match goal with |-derives (?F::?G) _ => constr:(here G F) end.
Ltac clash := let view:=top_h in
 let eq:=constr:(and_left _ _ _ view) in
 apply false_elim; first [exact (ArithmeticTreeDeductions.unary_distinct _ ERefl GEmpty _ _ ltac:(discriminate) eq)|exact (ArithmeticTreeDeductions.unary_distinct _ CVar GEmpty _ _ ltac:(discriminate) eq)|exact (ArithmeticTreeDeductions.unary_distinct _ ERefl CVar _ _ ltac:(discriminate) eq)|exact (ArithmeticTreeDeductions.unary_distinct _ CVar ERefl _ _ ltac:(discriminate) eq)].
Lemma read b G cap c d D t u A Q T (P:derives G (completed cap c (label b d D t u A)))
 (inc:derives G (Le cap Q)) (dest:derives G (model Q T (Succ Q))) :
 derives G (decoded Q T d D t (right_term b t u) A).
Proof.
 eapply (open_packet _ _ _ _ _ P); intros J f m a bound B. rewrite decoded_ren.
 pose proof (and_left _ _ _ (and_right _ _ _ B)) as old.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ B))) as raw.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ B))) as alternatives.
 moved m dest M. pose proof (transitive _ _ _ _ (bound 9 ltac:(lia)) (m _ inc)) as fit.
 pose (copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs fit old M).
 eapply or_elim; [exact alternatives|destruct b; clash|].
 eapply or_elim; [apply here| |].
 - destruct b; [clash|]. let top:=top_h in pose proof (and_left _ _ _ top) as E.
   match type of E with derives ?K _ => change (derives K (Eq (tj (rn f d) (rn f D) (rn f t) (rn f A)) (tj (a 0) (a 1) (a 2) (a 4)))) in E end.
   destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ E) as [hd [hD [ht hA]]].
   pose proof (copy _ _ raw) as origin. eapply emit; [do 2 apply under;exact origin|do 2 apply under;exact origin|].
   eapply transport_typing; [|exact hd|exact hD|exact hA|apply eq_reflexivity].
   eapply ArithmeticModelCarrier.original_fact; [do 2 apply under;exact fit|do 2 apply under;exact old|do 2 apply under;exact M|eapply and_right; apply here].
 - destruct b; [|clash]. let top:=top_h in pose proof (and_left _ _ _ top) as E.
   match type of E with derives ?K _ => change (derives K (Eq (ej (rn f d) (rn f D) (rn f t) (rn f u) (rn f A)) (ej (a 0) (a 1) (a 2) (a 3) (a 4)))) in E end.
   destruct (ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _ E) as [hd [hD [ht [hu hA]]]].
   let top:=top_h in pose proof (and_right _ _ _ top) as fields. eapply emit.
   all:eapply transport_typing; [|exact hd|exact hD|first [exact ht|exact hu|exact hA]|first [exact hA|apply eq_reflexivity]].
   all:eapply ArithmeticModelCarrier.original_fact; [do 2 apply under; exact fit|do 2 apply under;exact old|do 2 apply under;exact M|].
   + exact (and_left _ _ _ fields).
   + exact (and_left _ _ _ (and_right _ _ _ fields)).
   + exact (and_right _ _ _ (and_right _ _ _ fields)).
Qed.
Print Assumptions read.

Lemma write b G cap V R c d D t u A g reg x y (vc:derives G (Le V cap))
 (rt:derives G (Le R cap)) (space:derives G (Le (capacity V) cap)) (M:derives G (model V R (Succ V)))
 (raw:derives G (tree V R c (label b d D t u A)))
 (r:derives G (rows V R d D t (right_term b t u) A g reg x y)):
 derives G (completed cap c (label b d D t u A)).
Proof.
 pose proof (and_left _ _ _ r) as L. pose proof (and_left _ _ _ (and_right _ _ _ r)) as H.
 pose proof (and_right _ _ _ (and_right _ _ _ r)) as F.
 pose (a:=terms d D t (right_term b t u) A g reg x y V R).
 eapply (intro_packet (if b then equality else typing) _ _ _ _ a); [|exact space|exact M|exact raw|destruct b;apply eq_reflexivity|destruct b;[exact r|exact F]].
 intros [|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]] hn; try lia; cbn [a terms nth]; try assumption.
 all:eapply transitive; [|exact vc]; first [exact (within _ _ _ _ _ 0 F)|exact (within _ _ _ _ _ 0 L)|
   exact (within _ _ _ _ _ 0 H)|in_label L|in_label H|in_label F].
Qed.
Lemma with_rows G V R d D t u A Z (D0:derives G (decoded V R d D t u A))
 (use:forall J f, extends G J f -> forall g reg x y,
 derives J (rows (rn f V) (rn f R) (rn f d) (rn f D) (rn f t) (rn f u) (rn f A) g reg x y) ->
 derives J (rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact D0].
 apply (use _ _ (under_block 4 G V _) (Var 3) (Var 2) (Var 1) (Var 0)); apply here. Qed.
Definition pick q j := ArithmeticBoundedQuantifierBlocks.exists_block 1 q (completed (up 1 q) (Var 0) (up 1 j)).
Lemma pick_ren q j f : rename_formula f (pick q j) = pick (rn f q) (rn f j).
Proof. unfold pick; rewrite ArithmeticBoundedClauseSyntax.block_rename,completed_ren,!ArithmeticBoundedClauseSyntax.up_rename; reflexivity. Qed.
Lemma select_child i : forall js j, nth_error js i=Some j -> forall G V R q cs,
 derives G (Le V q) -> derives G (slots (length js) original V R q cs js) -> derives G (pick q j).
Proof.
 induction i; intros [|h js] j eq G V R q cs vq kids; try discriminate.
 all: eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact kids]; unfold ArithmeticQuantifierBlocks.raise; rewrite pick_ren.
 - inversion eq;subst j. let H:=top_h in pose proof (and_left _ _ _ (and_right _ _ _ H)) as root;
   pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as packet0.
   rewrite actual in packet0. eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>Var 1)).
   + intros; eapply transitive; [exact (within _ _ _ _ _ 0 root)|apply under; exact (ArithmeticBoundedQuantifierBlocks.push 2 V G _ vq)].
   + rewrite completed_sub,!ArithmeticLocalAssignments.assign_up; exact packet0.
 - let H:=top_h in pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as rest.
   cbn [nth_error] in eq. eapply (IHi (map (up 2) js) (up 2 j)); [rewrite nth_error_map,eq; reflexivity|apply under;exact (ArithmeticBoundedQuantifierBlocks.push 2 V G _ vq)|].
   rewrite length_map; exact rest.
Qed.
Lemma read_child G b q R d D t u A (M:derives G (model q R (Succ q))) (p:derives G (pick q (label b d D t u A))):
 derives G (decoded q R d D t (right_term b t u) A).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact p]. unfold ArithmeticQuantifierBlocks.raise; rewrite decoded_ren.
 pose (m:=under_block 1 G q (completed (up 1 q) (Var 0) (up 1 (label b d D t u A)))).
 moved m M MM. destruct b; [eapply (read true)|eapply (read false _ _ (Var 0) (up 1 d) (up 1 D) (up 1 t) (up 1 u) (up 1 A))]; [apply here|apply reflexive|exact MM|apply here|apply reflexive|exact MM].
Qed.
Print Assumptions write.
Print Assumptions select_child.
