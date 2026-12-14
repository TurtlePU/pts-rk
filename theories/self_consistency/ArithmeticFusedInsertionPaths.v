(** Finite reachability for successive guarded insertions. Vertices retain
    the cumulative amount, physical depth, context, subject and classifier.
    Reachability is membership in every closed subset of a fixed finite
    carrier containing the source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticFiniteSets ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
  ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticStructuralCallBounds ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
  ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticFusedZeroSelection ArithmeticFusedFutureInsertions
  ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureInsertionEnvelope ArithmeticRawExponentBudget ArithmeticPairEnvelope ArithmeticOffsetContextData ArithmeticFusedFutureEntry ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedInsertionPaths.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module I:=ArithmeticFusedFutureInsertions.ArithmeticFusedFutureInsertions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].
Definition box P:=Add (W.reach P) (I.box (W.core P)).
Definition node s n D t A:=tuple_term [s;n;D;t;A].
Definition limit P:=let b:=box P in node b (Add b b) b b b.
Definition choices P:=capacity (Succ (limit P)).
Definition rule P U s n D t A d I0 k Y y B:=Imp (Le (Add s d) (W.reach P))
  (Imp (W.possible P n D t A d I0 k Y y B)
    (Imp (member U (node s n D t A)) (member U (node (Add s d) (Add n d) Y y B)))).
Definition closed P U:=alls 11 (box P) (rule (W.up0 11 P) (up 11 U) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6)
  (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition stable P U x y:=Imp (closed P U) (Imp (member U x) (member U y)).
Definition link P x y:=alls 1 (choices P) (stable (W.up0 1 P) (Var 0) (up 1 x) (up 1 y)).
Definition path P x y:=And (Le x (limit P)) (And (Le y (limit P)) (link P x y)).

Lemma box_ren P f:rn f (box P)=box (W.ren f P).
Proof. unfold box,I.box,ArithmeticFusedZeroSelection.sum;reflexivity. Qed.
Lemma box_sub P f:sb f (box P)=box (W.sub f P).
Proof. unfold box,I.box,ArithmeticFusedZeroSelection.sum;reflexivity. Qed.
Lemma rule_ren P U s n D t A d I0 k Y y B f:rename_formula f (rule P U s n D t A d I0 k Y y B)=
  rule (W.ren f P) (rn f U) (rn f s) (rn f n) (rn f D) (rn f t) (rn f A)
    (rn f d) (rn f I0) (rn f k) (rn f Y) (rn f y) (rn f B).
Proof. unfold rule,node;cbn [rename_formula];rewrite W.possible_ren,!member_rename,!ArithmeticCallSyntax.tuple_rename;reflexivity. Qed.
Lemma rule_sub P U s n D t A d I0 k Y y B f:subst_formula f (rule P U s n D t A d I0 k Y y B)=
  rule (W.sub f P) (sb f U) (sb f s) (sb f n) (sb f D) (sb f t) (sb f A)
    (sb f d) (sb f I0) (sb f k) (sb f Y) (sb f y) (sb f B).
Proof. unfold rule,node;cbn [subst_formula];rewrite W.possible_sub,!member_subst,!ArithmeticCallSyntax.tuple_subst;reflexivity. Qed.
Lemma closed_ren P U f:rename_formula f (closed P U)=closed (W.ren f P) (rn f U).
Proof. unfold closed;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,rule_ren,W.ren_up,ArithmeticBoundedClauseSyntax.up_rename,box_ren;reflexivity. Qed.
Lemma closed_sub P U f:subst_formula f (closed P U)=closed (W.sub f P) (sb f U).
Proof. unfold closed;rewrite ArithmeticUniversalBlocks.block_subst,rule_sub,W.sub_up,ArithmeticGroundHornSyntax.lifted_up,box_sub;reflexivity. Qed.
Lemma stable_sub P U x y f:subst_formula f (stable P U x y)=stable (W.sub f P) (sb f U) (sb f x) (sb f y).
Proof. unfold stable;cbn [subst_formula];rewrite closed_sub,!member_subst;reflexivity. Qed.
Lemma link_ren P x y f:rename_formula f (link P x y)=link (W.ren f P) (rn f x) (rn f y).
Proof. unfold link,stable;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula].
  rewrite closed_ren,!member_rename,W.ren_up,!ArithmeticBoundedClauseSyntax.up_rename.
  unfold choices,limit,node,capacity;cbn [rename_term];rewrite ArithmeticCallSyntax.tuple_rename;cbn [map rename_term];rewrite box_ren;reflexivity. Qed.
Lemma node_ren s n D t A f:rn f (node s n D t A)=node (rn f s) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold node;rewrite ArithmeticCallSyntax.tuple_rename;reflexivity. Qed.
Lemma node_sub s n D t A f:sb f (node s n D t A)=node (sb f s) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold node;rewrite ArithmeticCallSyntax.tuple_subst;reflexivity. Qed.
Lemma limit_ren P f:rn f (limit P)=limit (W.ren f P).
Proof. unfold limit;rewrite node_ren;cbn [rename_term];rewrite box_ren;reflexivity. Qed.
Lemma limit_sub P f:sb f (limit P)=limit (W.sub f P).
Proof. unfold limit;rewrite node_sub;cbn [subst_term];rewrite box_sub;reflexivity. Qed.
Lemma link_sub P x y f:subst_formula f (link P x y)=link (W.sub f P) (sb f x) (sb f y).
Proof. unfold link;rewrite ArithmeticUniversalBlocks.block_subst,stable_sub,W.sub_up,!ArithmeticGroundHornSyntax.lifted_up.
  unfold choices,capacity;cbn [subst_term];rewrite limit_sub;reflexivity. Qed.
Lemma path_ren P x y f:rename_formula f (path P x y)=path (W.ren f P) (rn f x) (rn f y).
Proof. unfold path;cbn [rename_formula];rewrite link_ren,limit_ren;reflexivity. Qed.
Lemma path_sub P x y f:subst_formula f (path P x y)=path (W.sub f P) (sb f x) (sb f y).
Proof. unfold path;cbn [subst_formula];rewrite link_sub,limit_sub;reflexivity. Qed.
Lemma path_bounded P x y:bounded (path P x y).
Proof. unfold path,link,stable,closed,rule,W.possible,W.world,W.guard,W.room,I.world.
  apply bounded_and;[constructor|apply bounded_and;[constructor|apply alls_bounded,bounded_imp;[|apply bounded_imp;apply ArithmeticBoundedDigits.digit_bounded]]].
  apply alls_bounded. unfold ArithmeticFusedFutureInsertionEnvelope.band,ArithmeticRawExponentBudget.result,ArithmeticPairEnvelope.envelope.
  repeat first [apply ArithmeticBoundedDigits.digit_bounded|apply I.table_bounded|apply ArithmeticOffsetContextData.insertion_bounded
    |apply fact_bounded|apply bounded_and|apply bounded_imp|constructor].
Qed.
Definition use_link G P x y U (h:derives G (link P x y)) (b:derives G (Le U (choices P)))
  (c:derives G (closed P U)) (at_x:derives G (member U x)) : derives G (member U y).
Proof.
  pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>U) (fun _ _=>b) h) as take.
  rewrite stable_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in take.
  exact (imp_elim _ _ _ (imp_elim _ _ _ take c) at_x).
Defined.
Definition compose G P x y z (first:derives G (path P x y)) (second:derives G (path P y z)):derives G (path P x z).
Proof.
  apply and_intro;[field first|apply and_intro;[field second|]].
  pose proof (push 1 (choices P) G _ (and_right _ _ _ (and_right _ _ _ first))) as a.
  pose proof (push 1 (choices P) G _ (and_right _ _ _ (and_right _ _ _ second))) as b.
  unfold raise in a,b;rewrite link_ren in a,b.
  apply introduce,imp_intro,imp_intro.
  eapply use_link;[apply under,under;exact b|apply under,under,here|apply under,here|].
  eapply use_link;[apply under,under;exact a|apply under,under,here|apply under,here|apply here].
Defined.
Definition identity G P x (in_range:derives G (Le x (limit P))) : derives G (path P x x).
Proof. apply and_intro;[exact in_range|apply and_intro;[exact in_range|apply introduce,imp_intro,imp_intro,here]]. Defined.

Definition args (s n D t A d I0 k Y y B:term) i:=match i with
  |0=>B|1=>y|2=>Y|3=>k|4=>I0|5=>d|6=>A|7=>t|8=>D|9=>n|_=>s end.
Definition bounds G P s n D t A d I0 k Y y B (charge:derives G (Le (Add s d) (W.reach P)))
  (ask:derives G (W.possible P n D t A d I0 k Y y B)) :
  forall i,i<11->derives G (Le (args s n D t A d I0 k Y y B i) (box P)).
Proof.
  pose proof (and_right _ _ _ (and_left _ _ _ ask)) as raw.
  assert (hx:forall i,derives G (Le (nth i [n;D;k;Y] Zero) (Q.context_bound (W.core P)))).
  { intro i;apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [n;D;k;Y] i ltac:(field raw)). }
  assert (ht:forall v v' i,derives G (ArithmeticTypingOffsetOrigin.offset (W.core P) k d v v')->
    derives G (Le (nth i [k;d;v;v'] Zero) (Q.offset_bound (W.core P)))).
  { intros v v' i sh;apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Shift [k;d;v;v'] i sh). }
  intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] hi;try lia;cbn [args].
  all: first [solve [eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact charge|apply ArithmeticAdditionCancellation.extend_right]]]
    |eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold I.box].
  all: first [solve [eapply transitive with (t:=Q.offset_bound (W.core P));
      [first [exact (ht t y 2 ltac:(field ask))|exact (ht t y 3 ltac:(field ask))|exact (ht A B 2 ltac:(field ask))|exact (ht A B 3 ltac:(field ask))]|ArithmeticFusedZeroSelection.pick]]
    |solve [eapply transitive with (t:=Q.context_bound (W.core P));
      [first [exact (hx 0)|exact (hx 1)|exact (hx 2)|exact (hx 3)]|ArithmeticFusedZeroSelection.pick]]
    |solve [eapply transitive;[field raw|ArithmeticFusedZeroSelection.pick]]].
Defined.
Definition apply_rule G P U s n D t A d I0 k Y y B (c:derives G (closed P U))
  (charge:derives G (Le (Add s d) (W.reach P))) (w:derives G (W.possible P n D t A d I0 k Y y B))
  (m:derives G (member U (node s n D t A))) : derives G (member U (node (Add s d) (Add n d) Y y B)).
Proof.
  pose (f:=args s n D t A d I0 k Y y B).
  pose proof (ArithmeticUniversalBlocks.assigned 11 G _ _ f (bounds _ _ _ _ _ _ _ _ _ _ _ _ _ charge w) c) as take.
  rewrite rule_sub,W.sub_assign,!ArithmeticLocalAssignments.assign_up in take.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ take charge) w) m).
Defined.
Definition node_bound G P s n D t A (hs:derives G (Le s (box P))) (hn:derives G (Le n (Add (box P) (box P))))
  (hD:derives G (Le D (box P))) (ht:derives G (Le t (box P))) (hA:derives G (Le A (box P))) :
  derives G (Le (node s n D t A) (limit P)).
Proof. unfold limit,node;cbn [tuple_term];repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Definition edge G P s n D t A d I0 k Y y B (charge:derives G (Le (Add s d) (W.reach P)))
  (w:derives G (W.possible P n D t A d I0 k Y y B)) :
  derives G (path P (node s n D t A) (node (Add s d) (Add n d) Y y B)).
Proof.
  pose proof (bounds _ _ _ _ _ _ _ _ _ _ _ _ _ charge w) as fit.
  apply and_intro;[|apply and_intro].
  - eapply node_bound;[exact (fit 10 ltac:(lia))|eapply transitive;[exact (fit 9 ltac:(lia))|apply ArithmeticAdditionCancellation.extend_right]
    |exact (fit 8 ltac:(lia))|exact (fit 7 ltac:(lia))|exact (fit 6 ltac:(lia))].
  - eapply node_bound;[eapply transitive;[exact charge|apply ArithmeticAdditionCancellation.extend_right]
    |apply ArithmeticAdditionOrder.monotone;[exact (fit 9 ltac:(lia))|exact (fit 5 ltac:(lia))]
    |exact (fit 2 ltac:(lia))|exact (fit 1 ltac:(lia))|exact (fit 0 ltac:(lia))].
  - pose proof (push 1 (choices P) G _ w) as hw;unfold raise in hw;rewrite W.possible_ren in hw.
    pose proof (push 1 (choices P) G _ charge) as paid.
    apply introduce,imp_intro,imp_intro.
    unfold up,node;rewrite !ArithmeticCallSyntax.tuple_rename;cbn [map rename_term].
    eapply (apply_rule _ (W.up0 1 P) (Var 0) (up 1 s) (up 1 n) (up 1 D) (up 1 t) (up 1 A)
      (up 1 d) (up 1 I0) (up 1 k) (up 1 Y));[apply under,here|apply under,under;exact paid|apply under,under;exact hw|apply here].
Defined.
(** Bounded Separation interprets the quantified sets for any bounded EA
    property. Proving closure for that property suffices for path induction. *)
Definition induction G P x y A (ba:bounded A) (p:derives G (path P x y)) (hx:derives G (inst x A))
  (step:forall J f,(forall F,derives G F->derives J (rename_formula f F))->forall U,
    derives J (ArithmeticFiniteSets.realizes (rename_formula (lift_rename f) A) U (Succ (limit (W.ren f P)))) ->
    derives J (closed (W.ren f P) U)) : derives G (inst y A).
Proof.
  pose proof (renaming _ _ S p) as hp;rewrite path_ren in hp.
  pose proof (renaming _ _ S hx) as h0;rewrite ArithmeticClauseRenaming.renamed_instance in h0.
  eapply ex_elim;[exact (ArithmeticFiniteSets.separation G A (Succ (limit P)) ba)|].
  unfold shift_formula;rewrite ArithmeticClauseRenaming.renamed_instance.
  match goal with |- derives (?h::?J) _ => pose proof (and_right _ _ _ (here J h)) as table end.
  eapply forward;[eapply use_member;[exact table|apply ArithmeticSuccessorDeductions.successor_monotone,under;field hp]|].
  eapply (use_link _ (W.ren S P) (shift_term x) (shift_term y) (Var 0));
    [apply under;field hp|eapply and_left;apply here|eapply (step _ S _ (Var 0));exact table|].
  eapply backward;[eapply use_member;[exact table|apply ArithmeticSuccessorDeductions.successor_monotone,under;field hp]|apply under;exact h0].
  Unshelve. intros F h;apply under;exact (renaming _ _ S h).
Defined.

Definition post P x s n D t A:=Imp (path P x (node s n D t A))
  (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (W.core P)) n D t A).
Definition validity P x:=alls 5 (limit P) (post (W.up0 5 P) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma post_sub P x s n D t A f:subst_formula f (post P x s n D t A)=
  post (W.sub f P) (sb f x) (sb f s) (sb f n) (sb f D) (sb f t) (sb f A).
Proof. unfold post;cbn [subst_formula];rewrite path_sub,node_sub,ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Lemma post_ren P x s n D t A f:rename_formula f (post P x s n D t A)=
  post (W.ren f P) (rn f x) (rn f s) (rn f n) (rn f D) (rn f t) (rn f A).
Proof. unfold post;cbn [rename_formula];rewrite path_ren,node_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma validity_ren P x f:rename_formula f (validity P x)=validity (W.ren f P) (rn f x).
Proof. unfold validity;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,post_ren,W.ren_up,ArithmeticBoundedClauseSyntax.up_rename,limit_ren;reflexivity. Qed.
Lemma validity_sub P x f:subst_formula f (validity P x)=validity (W.sub f P) (sb f x).
Proof. unfold validity;rewrite ArithmeticUniversalBlocks.block_subst,post_sub,W.sub_up,ArithmeticGroundHornSyntax.lifted_up,limit_sub;reflexivity. Qed.
Lemma validity_bounded P x:bounded (validity P x).
Proof. apply alls_bounded,bounded_imp;[apply path_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded]. Qed.
Definition observe G P x s n D t A (good:derives G (validity P x)) (h:derives G (path P x (node s n D t A))) :
  derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (W.core P)) n D t A).
Proof.
  pose (f:=fun i=>match i with 0=>A|1=>t|2=>D|3=>n|_=>s end).
  assert (fits:forall i,i<5->derives G (Le (f i) (limit P))).
  { intros [|[|[|[|[|i]]]]] hi;try lia;unfold f.
    all: eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ h))];
    first [exact (ArithmeticCallBounds.field 0 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 1 [s;n;D;t;A] G)
      |exact (ArithmeticCallBounds.field 2 [s;n;D;t;A] G)|exact (ArithmeticCallBounds.field 3 [s;n;D;t;A] G)
      |exact (ArithmeticCallBounds.field 4 [s;n;D;t;A] G)]. }
  pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ f fits good) as selected.
  rewrite post_sub,W.sub_assign,ArithmeticLocalAssignments.assign_up in selected;exact (imp_elim _ _ _ selected h).
Defined.
Definition transport G P x y (v:derives G (validity P x)) (p:derives G (path P x y)) : derives G (validity P y).
Proof.
  pose proof (push 5 (limit P) G _ v) as prior;unfold raise in prior;rewrite validity_ren in prior.
  pose proof (push 5 (limit P) G _ p) as prefix;unfold raise in prefix;rewrite path_ren in prefix.
  apply introduce,imp_intro;eapply observe;[apply under;exact prior|eapply compose;[apply under;exact prefix|apply here]].
Defined.
End ArithmeticFusedInsertionPaths.
Print Assumptions ArithmeticFusedInsertionPaths.compose.
Print Assumptions ArithmeticFusedInsertionPaths.edge.
Print Assumptions ArithmeticFusedInsertionPaths.induction.
Print Assumptions ArithmeticFusedInsertionPaths.validity_sub.
Print Assumptions ArithmeticFusedInsertionPaths.transport.
