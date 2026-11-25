(** Preserve fixed-origin replacement entries across arbitrary retained
    insertions. The protected gap is the initial gap plus the amount
    spent by the path. The same gap controls lookup and terminal typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticOffsetLookupSyntax
 ArithmeticFixedOriginSyntax ArithmeticFusedFutureMixedPrefix ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedEntries ArithmeticFusedScopedPaths ArithmeticFusedInsertionPaths ArithmeticFusedGradedPaths
 ArithmeticFusedFixedTrail ArithmeticFusedResidualObservation ArithmeticFusedVertexInduction.
Module ArithmeticFusedFixedPaths.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module F:=ArithmeticFusedFutureGuardedEntries.ArithmeticFusedFutureGuardedEntries.
Module I:=ArithmeticFusedVertexInduction.ArithmeticFusedVertexInduction.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Local Abbreviation ctx Q n X := (fact (Q.scope_table Q) (Succ (Q.scope_bound Q)) Context [n;X]).
Local Abbreviation middle:=ArithmeticFusedFutureMixedPrefix.middle.
Local Abbreviation entry:=ArithmeticFixedOriginSyntax.entry.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation limit:=ArithmeticFusedInsertionPaths.limit.
Local Abbreviation rn:=rename_term.
Local Abbreviation sb:=subst_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let p:=constr:(and_right _ _ _ h) in field p].

Definition certificate Q n D p X u V := And (ctx Q (Add n p) X) (And (middle Q D X p) (entry Q n D p u V)).
Definition value Q n D p a l X u V := And (Eq l (Add n (Add p a))) (certificate Q n D (Add p a) X u V).
Lemma certificate_ren Q n D p X u V f : rename_formula f (certificate Q n D p X u V)=
 certificate (Q.rename_parameters f Q) (rn f n) (rn f D) (rn f p) (rn f X) (rn f u) (rn f V).
Proof. unfold certificate,ArithmeticFusedFutureMixedPrefix.middle;cbn [rename_formula];rewrite fact_rename,
 ArithmeticOffsetLookupSyntax.mapped_rename,ArithmeticFixedOriginSyntax.entry_rename;reflexivity. Qed.
Lemma certificate_sub Q n D p X u V f : subst_formula f (certificate Q n D p X u V)=
 certificate (Q.subst_parameters f Q) (sb f n) (sb f D) (sb f p) (sb f X) (sb f u) (sb f V).
Proof. unfold certificate,ArithmeticFusedFutureMixedPrefix.middle;cbn [subst_formula];rewrite fact_subst,
 ArithmeticOffsetLookupSyntax.mapped_subst,ArithmeticFixedOriginSyntax.entry_subst;reflexivity. Qed.
Lemma value_ren Q n D p a l X u V f : rename_formula f (value Q n D p a l X u V)=
 value (Q.rename_parameters f Q) (rn f n) (rn f D) (rn f p) (rn f a) (rn f l) (rn f X) (rn f u) (rn f V).
Proof. unfold value;cbn [rename_formula];rewrite certificate_ren;reflexivity. Qed.
Lemma value_sub Q n D p a l X u V f : subst_formula f (value Q n D p a l X u V)=
 value (Q.subst_parameters f Q) (sb f n) (sb f D) (sb f p) (sb f a) (sb f l) (sb f X) (sb f u) (sb f V).
Proof. unfold value;cbn [subst_formula];rewrite certificate_sub;reflexivity. Qed.
Lemma value_bounded Q n D p a l X u V : bounded (value Q n D p a l X u V).
Proof. unfold value,certificate;repeat first [apply bounded_and|apply fact_bounded|apply ArithmeticFixedOriginSyntax.entry_bounded|
 apply ArithmeticOffsetLookupSyntax.mapped_bounded|constructor]. Qed.
Definition gap_equal G Q n D p p' X u V (eq:derives G (Eq p p')) (h:derives G (certificate Q n D p X u V)):
 derives G (certificate Q n D p' X u V).
Proof.
 pose proof (eq_subst G p p' (certificate (Q.rename_parameters S Q) (shift_term n) (shift_term D)
   (Var 0) (shift_term X) (shift_term u) (shift_term V)) eq) as move.
 unfold inst in move;rewrite !certificate_sub,!Q.parameters_inst,!instantiate_shift_term in move;exact (move h).
Defined.
Definition initialize G Q n D p X u V r (anchor:derives G (F.root_data Q n D p X r))
 (e:derives G (entry Q n D p u V)):derives G (value Q n D p Zero (Add n p) X u V).
Proof.
 apply and_intro.
 - apply addition_right,symmetry,arithmetic,addition_zero.
 - eapply gap_equal;[apply symmetry,arithmetic,addition_zero|].
   apply and_intro;[field anchor|apply and_intro;[field anchor|exact e]].
Defined.
Definition anchor_at G Q n D p X u V e
 (m:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (root:derives G (ctx Q n D))
 (fit:derives G (Le (Add p e) (Q.amount Q))) (h:derives G (certificate Q n D p X u V)):
 derives G (F.root_data Q n D p X e).
Proof. apply and_intro;[exact m|apply and_intro;[exact root|apply and_intro;[field h|apply and_intro;[field h|exact fit]]]]. Defined.
Local Lemma world_inst Q x : W.sub (replace_zero x) (W.ren S Q)=Q.
Proof. destruct Q;unfold W.ren,W.sub;cbn [W.core W.root W.reach W.price];rewrite Q.parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Definition source_at G Q l l' X u V d I k Y y B (eq:derives G (Eq l l'))
 (call:derives G (H.possible Q l X u V d I k Y y B)):derives G (H.possible Q l' X u V d I k Y y B).
Proof.
 pose proof (eq_subst G l l' (H.possible (W.ren S Q) (Var 0) (shift_term X) (shift_term u) (shift_term V)
   (shift_term d) (shift_term I) (shift_term k) (shift_term Y) (shift_term y) (shift_term B)) eq) as move.
 unfold inst in move;rewrite !H.possible_sub,!world_inst,!instantiate_shift_term in move;exact (move call).
Defined.
Definition step G Q n D p r m seed g a l X u V d I k Y y B
 (base:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (root:derives G (ctx Q n D))
 (paid:derives G (Le (Add p r) (Q.amount Q))) (charge:derives G (Le (Add a d) r))
 (call:derives G (P.possible (W.Parameters Q n r m) seed g l X u V d I k Y y B))
 (current:derives G (value Q n D p a l X u V)):
 derives G (value Q n D p (Add a d) (Add l d) Y y B).
Proof.
 pose proof (and_left _ _ _ current) as depth.
 pose proof (and_right _ _ _ current) as cert.
 assert (fit:derives G (Le (Add (Add p a) (Add d Zero)) (Q.amount Q))).
 { eapply left_equality;[apply symmetry;eapply ArithmeticEquality.transitivity;
     [apply addition_right,arithmetic,addition_zero|apply ArithmeticAdditionAssociativity.associative]|].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|exact paid]. }
 pose proof (ArithmeticFusedFixedTrail.advance G Q n D (Add p a) X d Zero r m u V I k Y y B
   (anchor_at _ _ _ _ _ _ _ _ _ base root fit cert) (and_right _ _ _ (and_right _ _ _ cert))
   (source_at _ _ _ _ _ _ _ _ _ _ _ _ _ depth (and_left _ _ _ call))) as next.
 apply and_intro.
 - eapply ArithmeticEquality.transitivity;[apply addition_left;exact depth|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
   apply addition_right,ArithmeticAdditionAssociativity.associative.
 - eapply gap_equal;[apply ArithmeticAdditionAssociativity.associative|].
   apply and_intro;[field (and_left _ _ _ next)|apply and_intro;[field (and_left _ _ _ next)|field next]].
Defined.
Definition residual G Q n D p r m a l X u V e
 (base:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (root:derives G (ctx Q n D))
 (paid:derives G (Le (Add p r) (Q.amount Q))) (charge:derives G (Le (Add a e) r))
 (current:derives G (value Q n D p a l X u V)):derives G (W.all (W.Parameters Q n e m) l X u V).
Proof.
 pose proof (and_right _ _ _ current) as cert.
 assert (fit:derives G (Le (Add (Add p a) e) (Q.amount Q))).
 { eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact charge|exact paid]. }
 pose (w:=W.Parameters Q n e m).
 pose proof (eq_subst G (Add n (Add p a)) l
   (W.all (W.ren S w) (Var 0) (shift_term X) (shift_term u) (shift_term V))
   (symmetry _ _ _ (and_left _ _ _ current))) as move.
 unfold inst in move;rewrite !W.all_sub,!world_inst,!instantiate_shift_term in move;apply move.
 eapply F.fixed;[eapply anchor_at;[exact base|exact root|exact fit|exact cert]|field cert].
Defined.
Definition terminal G Q n D p r m a l X u V
 (base:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (root:derives G (ctx Q n D))
 (paid:derives G (Le (Add p r) (Q.amount Q))) (current:derives G (value Q n D p a l X u V)):
 derives G (O.terminal (W.Parameters Q n r m) a l X u V).
Proof.
 pose proof (push 1 r G _ base) as mb;unfold raise in mb;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mb.
 pose proof (push 1 r G _ root) as rt;unfold raise in rt;rewrite fact_rename in rt.
 pose proof (push 1 r G _ paid) as fit.
 pose proof (push 1 r G _ current) as v;unfold raise in v;rewrite value_ren in v.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (residual _ (Q.up_parameters 1 Q) (up 1 n) (up 1 D) (up 1 p) (up 1 r) (up 1 m) (up 1 a)
   (up 1 l) (up 1 X) (up 1 u) (up 1 V) (Var 0));[apply under;exact mb|apply under;exact rt|
     apply under;exact fit|apply here|apply under;exact v].
Defined.
Definition motive Q n D p := value (Q.up_parameters 5 Q) (up 5 n) (up 5 D) (up 5 p)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Lemma motive_ren Q n D p f a l X u V :
 I.value (motive Q n D p) (fun i=>Var(f i)) a l X u V =
 value (Q.rename_parameters f Q) (rn f n) (rn f D) (rn f p) a l X u V.
Proof.
 unfold I.value,motive;rewrite value_sub,!I.bindings_ren_up.
 f_equal;unfold Q.subst_parameters,Q.up_parameters,Q.rename_parameters;rewrite Q.map_parameters_compose.
 apply Q.map_parameters_ext;intro z;apply I.bindings_ren_up.
Qed.
Lemma motive_id Q n D p a l X u V : I.value (motive Q n D p) Var a l X u V = value Q n D p a l X u V.
Proof.
 unfold I.value,motive;rewrite value_sub,!I.bindings_up,!subst_term_identity.
 f_equal;unfold Q.subst_parameters,Q.up_parameters,Q.rename_parameters;rewrite Q.map_parameters_compose.
 rewrite <-(Q.map_parameters_identity Q) at 2;apply Q.map_parameters_ext;intro z.
 change (sb (I.bindings Var a l X u V) (up 5 z)=z);rewrite I.bindings_up;apply subst_term_identity.
Qed.

Definition on_path G Q n D p X r m seed g u V a l Y y B (anchor:derives G (F.root_data Q n D p X r))
 (en:derives G (entry Q n D p u V))
 (trail:derives G (P.path (W.Parameters Q n r m) seed g (node Zero (Add n p) X u V) (node a l Y y B))):
 derives G (value Q n D p a l Y y B).
Proof.
 rewrite <-motive_id.
 eapply (I.on_path G (W.Parameters Q n r m) seed g (motive Q n D p) Zero (Add n p) X u V a l Y y B).
 - apply value_bounded.
 - rewrite motive_id;exact (initialize _ _ _ _ _ _ _ _ _ anchor en).
 - exact trail.
 - intros J f move a0 n0 D0 t0 A0 d it k dst t1 A1 charge ask old.
   rewrite motive_ren in old|-*.
   pose proof (move _ anchor) as src;rewrite F.root_ren in src.
   eapply step;[field src|field src|field src|exact charge|exact ask|exact old].
Defined.
Definition valid G Q n D p X r m seed g u V (anchor:derives G (F.root_data Q n D p X r))
 (en:derives G (entry Q n D p u V)):
 derives G (O.validity (W.Parameters Q n r m) seed g (node Zero (Add n p) X u V)).
Proof.
 pose (w:=W.Parameters Q n r m).
 pose proof (push 5 (limit w) G _ anchor) as src;unfold raise in src;rewrite F.root_ren in src.
 pose proof (push 5 (limit w) G _ en) as old;unfold raise in old;rewrite ArithmeticFixedOriginSyntax.entry_rename in old.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?h::?J) _=>pose proof (here J h) as trail end.
 unfold up in trail;rewrite H.node_ren in trail.
 eapply (terminal _ (Q.up_parameters 5 Q) (up 5 n) (up 5 D) (up 5 p) (up 5 r) (up 5 m));
   [apply under;field src|apply under;field src|apply under;field src|].
 eapply on_path;[apply under;exact src|apply under;exact old|exact trail].
Defined.
End ArithmeticFusedFixedPaths.
Print Assumptions ArithmeticFusedFixedPaths.step.
Print Assumptions ArithmeticFusedFixedPaths.on_path.
Print Assumptions ArithmeticFusedFixedPaths.valid.
