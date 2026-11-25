(** A real higher-rank beta transition for a lambda substituted into a function position. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryFunctionality
 ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticIdentityEnvironmentSyntax ArithmeticFusedIdentityLimit
 ArithmeticRawSingleSubstitution ArithmeticSubstitutionModelRecovery ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier
 ArithmeticNormalEnvironmentBounds ArithmeticTermTowerBounds ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticBinaryConstructors
 ArithmeticScopeCarrier ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticJointApplicationBounds ArithmeticFusedZeroReplaySyntax
 ArithmeticFusedZeroReplay ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicFields ArithmeticWorkerBodyAtomicSubstitution
 ArithmeticWorkerBodyRankOneOrigin ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodySiblingOrigin ArithmeticOriginalModelExistence
 ArithmeticBoundedQuantifierBlocks ArithmeticFusedWorkerStep ArithmeticDigitSubstitution ArithmeticFactTransport ArithmeticFiniteSetActions ArithmeticScopeModelRecovery ArithmeticWorkerBodyAtomicResult ArithmeticShiftCancellation ArithmeticWorkerBodyWeakField ArithmeticWorkerBodyFunctionalRoom ArithmeticWorkerBodyAtomicPrice ArithmeticFusedZeroHead ArithmeticReadbackImageSyntax ArithmeticNumericConstructors.

Module ArithmeticWorkerBodyFunctionalArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax.

Import ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyAtomicResult.ArithmeticWorkerBodyAtomicResult.
Local Ltac select p:=ArithmeticWorkerBodyRankOneResult.select_from p.
Local Ltac pair_bounds:=first [assumption|apply reflexive|apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[pair_bounds|pair_bounds]].
Import ArithmeticWorkerBodyWeakField.ArithmeticWorkerBodyWeakField.
Definition identity_packet N w n:=BEx (identity_limit w) (And (identity (rename_parameters S N) (shift_term n) (Var 0))
 (envscope (rename_parameters S N) (shift_term n) (Var 0))).
Lemma id_packet_rename N w n f:rename_formula f (identity_packet N w n)=
 identity_packet (rename_parameters f N) (rename_term f w) (rename_term f n).
Proof. unfold identity_packet,BEx,identity,envscope;cbn [rename_formula rename_term];rewrite !rename_shift,id_rename,!ArithmeticHereditaryFacts.fact_rename;
 cbn [map rename_term lift_rename];unfold rename_parameters;cbn;rewrite !rename_shift;reflexivity. Qed.
Definition introduce_id G N w n I
 (BI:derives G (Le I (identity_limit w))) (HI:derives G (identity N n I)) (SI:derives G (envscope N n I)):
 derives G (identity_packet N w n).
Proof. apply (ex_intro _ _ I);unfold inst,identity,envscope,ArithmeticHereditaryFacts.fact;cbn [subst_formula subst_term replace_zero].
 rewrite !fact_subst,!instantiate_shift_term;cbn [map subst_term replace_zero rename_parameters map_parameters worker_table worker_bound].
 fold shift_term;rewrite !instantiate_shift_term;apply and_intro;[exact BI|apply and_intro;assumption]. Defined.
Definition choose_in G N w n L (M:derives G (conditions N)) (RES:derives G (reserve N w)) (depth:derives G (Le n w))
 (ML:derives G (ArithmeticHereditaryFacts.model (identity_limit w) (syntax_table N) (Succ (syntax_bound N)) L (Succ (identity_limit w)))):
 derives G (identity_packet N w n).
Proof.
 assert (ID:derives G (Le (identity_limit w) (worker_bound N))) by (eapply and_left;exact RES).
 pose proof (ArithmeticElementaryIdentityExport.identity_at G w (syntax_bound N) (identity_limit w) (syntax_table N) L n
  (original_model _ _ M) ML (transitive _ _ _ _ ID (syntax_room _ _ M)) (reflexive _ _) depth) as EX.
 pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S RES) as PR;rewrite reserve_rename in PR.
 pose proof (renaming _ _ S ML) as PL;rewrite ArithmeticHereditaryFacts.model_rename,id_rename in PL;cbn [rename_term] in PL;rewrite id_rename in PL.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite id_packet_rename.
 eapply (introduce_id _ (rename_parameters S N) (shift_term w) (shift_term n) (Var 0)).
 - match goal with |-derives (?F::?C) _=>exact (shifted_id_bound _ w _ (and_left _ _ _ (here C F))) end.
 - eapply (widen_identity _ (rename_parameters S N) (shift_term w) (shift_term L));[relax PM|relax PR|relax PL|].
   match goal with |-derives (?F::?C) _=>exact (shifted_id _ w L ArithmeticHereditaryProgram.Identity _ (and_left _ _ _ (and_right _ _ _ (here C F)))) end.
 - eapply (widen_identity _ (rename_parameters S N) (shift_term w) (shift_term L));[relax PM|relax PR|relax PL|].
   match goal with |-derives (?F::?C) _=>exact (shifted_id _ w L ArithmeticHereditaryProgram.EnvScope _ (and_right _ _ _ (and_right _ _ _ (here C F)))) end.
Defined.
Definition choose G N w n (M:derives G (conditions N)) (RES:derives G (reserve N w)) (depth:derives G (Le n w)):
 derives G (identity_packet N w n).
Proof.
 pose proof (renaming _ _ S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S RES) as PR;rewrite reserve_rename in PR.
 pose proof (renaming _ _ S depth) as PN;cbn [rename_formula] in PN.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (identity_limit w) (syntax_table N) (Succ (syntax_bound N)) (Succ (identity_limit w)))|].
 unfold shift_formula;rewrite id_packet_rename.
 eapply (choose_in _ (rename_parameters S N) (shift_term w) (shift_term n) (Var 0));[relax PM|relax PR|relax PN|].
 match goal with |-derives (?F::?C) _=>exact (shifted_id_model _ N w (Var 0) (and_right _ _ _ (here C F))) end.
Defined.

Import ArithmeticWorkerBodyFunctionalRoom.ArithmeticWorkerBodyFunctionalRoom.
Definition entering N w r n Ann t a h c k:=
 And (conditions N) (And (Le (ArithmeticTermTowerBounds.iterate 466 w) (worker_bound N))
 (And (Le (Succ r) w) (And (Le n w) (And (Le (binary TLam Ann t) w)
 (And (Le a w) (And (Le h w) (And (Le c w) (And (Le k w)
 (And (seen true N n (binary TLam Ann t)) (And (seen false N n a) (And (seen true N n c)
 (And (scoped N (Succ n) h) (And (scoped N (Succ n) k) (And (shift N a h) (shift N c k))))))))))))))).
Definition result N w r n Ann t h c k:=And
 (produced N w (Succ r) n (body h) (binary TLam Ann t))
 (observed N (Succ r) n k (binary TLam Ann t) c).
Lemma body_rename h f:rename_term f (body h)=body (rename_term f h).
Proof. unfold body;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma entering_rename N w r n Ann t a h c k f:rename_formula f (entering N w r n Ann t a h c k)=
 entering (rename_parameters f N) (rename_term f w) (rename_term f r) (rename_term f n) (rename_term f Ann) (rename_term f t)
 (rename_term f a) (rename_term f h) (rename_term f c) (rename_term f k).
Proof. unfold entering,seen,scoped,shift;cbn [rename_formula];rewrite conditions_rename,ArithmeticTermTowerBounds.iterate_rename,
 !fact_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma result_rename N w r n Ann t h c k f:rename_formula f (result N w r n Ann t h c k)=
 result (rename_parameters f N) (rename_term f w) (rename_term f r) (rename_term f n) (rename_term f Ann) (rename_term f t)
 (rename_term f h) (rename_term f c) (rename_term f k).
Proof. unfold result;cbn [rename_formula];rewrite produced_rename,observed_rename,body_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition inner G N w r n Ann t a h c k (H:derives G (entering N w r n Ann t a h c k)):
 derives G (source N w r n t a).
Proof. assert (M:derives G (conditions N)) by (select H).
 assert (bdy:derives G (Le t w)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply (ArithmeticBinaryConstructors.second_bound _ TLam Ann t)|select H]).
 assert (Nbody:derives G (seen true N (Succ n) t)) by
 (exact (ArithmeticFusedZeroHead.second G N ArithmeticBinaryConstructors.LamNode n Ann t M ltac:(select H))).
 unfold source;apply and_intro;[exact M|apply and_intro;[eapply ArithmeticWorkerBodyAtomicPrice.price;select H|]].
 apply and_intro;[apply ArithmeticCallBounds.forget_successor;select H|].
 apply and_intro;[select H|apply and_intro;[exact bdy|apply and_intro;[select H|apply and_intro;[exact Nbody|select H]]]].
Defined.
Local Ltac fit G N w room :=
 eapply (charge G N w);[exact room|cbn;lia|];
 intros [|[|[|[|[|[|i]]]]]] len;cbn [length nth] in *;first [assumption|apply zero|lia].
Definition finish G N w r n Ann t a h c k I x (H:derives G (entering N w r n Ann t a h c k))
 (BI:derives G (Le I (identity_limit w))) (HI:derives G (identity N n I)) (SI:derives G (envscope N n I))
 (BX:derives G (Le x (ArithmeticWorkerBodyRankOneResult.code w)))
 (FX:derives G (observed N r n t a x)) (NX:derives G (seen true N n x)):
 derives G (result N w r n Ann t h c k).
Proof.
 pose (U:=binary TLam Ann t). pose (E:=binary GExtend I U).
 assert (M:derives G (conditions N)) by (select H).
 assert (room:derives G (Le (ArithmeticTermTowerBounds.iterate 466 w) (worker_bound N))) by (select H).
 pose proof (ArithmeticWorkerBodyAtomicPrice.price G N w room) as reserve_room.
 assert (ww:derives G (Le w (worker_bound N))) by (eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact room]).
 assert (scopeU:derives G (scoped N n U)) by (eapply (ArithmeticWorkerBodyRankOneOrigin.scoped _ N);
 [exact M|eapply transitive;[select H|exact ww]|eapply transitive;[select H|exact ww]|select H]).
 assert (normal_a:derives G (seen true N n a)) by (eapply ArithmeticWorkerBodyAtomicFields.promote;[exact M|select H]).
 assert (Rh:derives G (replaced N (Succ r) n E h a)) by
 (apply (weak G N w (Succ r) n h U a I);unfold data;repeat first [assumption|select H|apply and_intro]).
 assert (Rk:derives G (replaced N (Succ r) n E k c)) by
 (apply (weak G N w (Succ r) n k U c I);unfold data;repeat first [assumption|select H|apply and_intro]).
 assert (EL:derives G (Le E (large w))) by (apply environment;[exact BI|select H]).
 assert (VL:derives G (Le (body h) (large w))) by (apply application;select H).
 assert (XL:derives G (Le x (large w))) by (apply output;exact BX).
 assert (UL:derives G (Le U (large w))) by (apply current;select H).
 assert (aL:derives G (Le a (large w))) by (apply current;select H).
 assert (hL:derives G (Le h (large w))) by (apply current;select H).
 assert (cL:derives G (Le c (large w))) by (apply current;select H).
 assert (kL:derives G (Le k (large w))) by (apply current;select H).
 assert (nL:derives G (Le n (large w))) by (apply current;select H).
 assert (rL:derives G (Le (Succ r) (large w))) by (apply current;select H).
 assert (xL:derives G (Le variable (large w))) by
 (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticBinaryConstructors.first_bound G TApp variable h)|exact VL]).
 assert (cz:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [Zero;Zero])).
 { eapply ArithmeticNumericConstructors.zero;[exact (original_model _ _ M)|]. eapply transitive;[|exact (syntax_room _ _ M)];fit G N w room. }
 assert (get:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.EnvGet [E;Zero;U])).
 { eapply ArithmeticHereditaryConstructors.get_zero;[exact (worker_model _ _ M)|fit G N w room]. }
 assert (var:derives G (replaced N (Succ r) n E variable U)).
 { eapply ArithmeticHereditaryConstructors.replace_variable;[exact (worker_model _ _ M)|exact get|exact cz|fit G N w room]. }
 assert (push0:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;U;E])).
 { eapply ArithmeticHereditaryConstructors.push_zero;[exact (worker_model _ _ M)|exact HI|fit G N w room]. }
 assert (ap:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply [Succ r;n;U;a;x])).
 { eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model _ _ M)|exact FX|fit G N w room]. }
 assert (parent:derives G (replaced N (Succ r) n E (body h) x)).
 { eapply ArithmeticHereditaryConstructors.replace_application;[exact (worker_model _ _ M)|exact var|exact Rh|exact ap|fit G N w room]. }
 apply and_intro.
 - apply (produce G N w (Succ r) n (body h) U x);[exact BX| |exact NX].
   eapply ArithmeticFusedWorkerStep.body_sub;[exact M|exact push0|exact parent|fit G N w room].
 - eapply ArithmeticFusedWorkerStep.body_sub;[exact M|exact push0|exact Rk|fit G N w room].
Defined.

Definition with_identity G N w r n Ann t a h c k I (H:derives G (entering N w r n Ann t a h c k))
 (BI:derives G (Le I (identity_limit w))) (HI:derives G (identity N n I)) (SI:derives G (envscope N n I)):
 derives G (result N w r n Ann t h c k).
Proof.
 pose proof (total G N w r n t a (inner _ _ _ _ _ _ _ _ _ _ _ H)) as EX.
 pose proof (renaming _ _ S H) as PH;rewrite entering_rename in PH.
 pose proof (renaming _ _ S BI) as PB;cbn [rename_formula] in PB;rewrite id_rename in PB.
 unfold identity in HI;pose proof (renaming _ _ S HI) as PI;rewrite ArithmeticHereditaryFacts.fact_rename in PI.
 unfold envscope in SI;pose proof (renaming _ _ S SI) as PS;rewrite ArithmeticHereditaryFacts.fact_rename in PS.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite result_rename.
 eapply (finish _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term Ann) (shift_term t)
 (shift_term a) (shift_term h) (shift_term c) (shift_term k) (shift_term I) (Var 0));[relax PH|relax PB|relax PI|relax PS| | |].
 - match goal with |-derives (?F::?C) _=>pose proof (and_left _ _ _ (here C F)) as B end.
   match type of B with derives ?Ctx _=>change (derives Ctx (Le (Var 0) (shift_term (ArithmeticWorkerBodyRankOneResult.code w)))) in B end.
   unfold shift_term;rewrite <-ArithmeticWorkerBodyRankOneResult.code_rename;exact B.
 - match goal with |-derives (?F::?C) _=>exact (and_left _ _ _ (and_right _ _ _ (here C F))) end.
 - match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (and_right _ _ _ (here C F))) end.
Defined.
Definition construct G N w r n Ann t a h c k (H:derives G (entering N w r n Ann t a h c k)):
 derives G (result N w r n Ann t h c k).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 assert (R:derives G (reserve N w)) by (apply ArithmeticWorkerBodyAtomicPrice.price;select H).
 pose proof (choose G N w n M R ltac:(select H)) as EX.
 pose proof (renaming _ _ S H) as PH;rewrite entering_rename in PH.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite result_rename.
 eapply (with_identity _ (rename_parameters S N) (shift_term w) (shift_term r) (shift_term n) (shift_term Ann) (shift_term t)
 (shift_term a) (shift_term h) (shift_term c) (shift_term k) (Var 0));[relax PH| | |].
 - match goal with |-derives (?F::?C) _=>exact (shifted_id_bound _ w _ (and_left _ _ _ (here C F))) end.
 - match goal with |-derives (?F::?C) _=>exact (and_left _ _ _ (and_right _ _ _ (here C F))) end.
 - match goal with |-derives (?F::?C) _=>exact (and_right _ _ _ (and_right _ _ _ (here C F))) end.
Defined.
Definition exact_pair G N w r n D outer Ann t a h c k v A
 (H:derives G (entering N w r n Ann t a h c k))
 (packet:derives G (ArithmeticFusedWorkerStep.value N (Succ r) n D outer (body h) k (binary TLam Ann t) v A)):
 derives G (And (Le v (ArithmeticWorkerBodyRankOneResult.code w)) (Eq c A)).
Proof.
 pose proof (construct _ _ _ _ _ _ _ _ _ _ _ H) as trace.
 assert (M:derives G (conditions N)) by (select H).
 apply and_intro.
 - eapply (observed_bound _ N w (Succ r) n (body h) (binary TLam Ann t));[exact M|eapply and_left;exact packet|eapply and_left;exact trace].
 - eapply (ArithmeticHereditaryFunctionality.substitute_unique _ (ArithmeticWorkerBodySiblingOrigin.frame N) (Succ r) Zero n k (binary TLam Ann t));
   [exact (ArithmeticWorkerBodySiblingOrigin.functional _ _ M)|eapply and_right;exact trace|eapply and_left;eapply and_right;exact packet].
Defined.
Import ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition generated G N w r n D outer Ann t a h c k B F A
 (H:derives G (entering N w r n Ann t a h c k))
 (packet:derives G (ArithmeticFusedWorkerStep.completed N B (Succ r) n D outer (body h) k (binary TLam Ann t)))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply
 [Succ (Succ r);n;binary TLam outer (body h);binary TLam Ann t;F]))
 (type:derives G (typing N n D F A)):
 derives G (And (Le F (ArithmeticWorkerBodyRankOneResult.code w)) (Eq c A)).
Proof.
 assert (M:derives G (conditions N)) by (select H).
 pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite entering_rename in PH.
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ app) as PA;unfold raise in PA;rewrite ArithmeticHereditaryFacts.fact_rename in PA;cbn [map rename_term] in PA;
 rewrite !ArithmeticBinaryConstructors.binary_rename,body_rename in PA.
 pose proof (push 2 B G _ type) as PY;unfold raise in PY;rewrite typing_rename in PY.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact packet].
 unfold raise;cbn [rename_formula];rewrite ArithmeticWorkerBodyRankOneResult.code_rename.
 match goal with |-derives (?K::?Ctx) _=>
 pose proof (here Ctx K) as P;
 change (derives (K::Ctx) (ArithmeticFusedWorkerStep.value (up_parameters 2 N) (Succ (up 2 r)) (up 2 n) (up 2 D) (up 2 outer)
 (up 2 (body h)) (up 2 k) (up 2 (binary TLam Ann t)) (Var 1) (Var 0))) in P;
 unfold up in P;rewrite body_rename,ArithmeticBinaryConstructors.binary_rename in P;
 pose proof (exact_pair _ (up_parameters 2 N) (up 2 w) (up 2 r) (up 2 n) (up 2 D) (up 2 outer) (up 2 Ann) (up 2 t)
 (up 2 a) (up 2 h) (up 2 c) (up 2 k) (Var 1) (Var 0) (under _ _ _ PH) P) as result_pair;
 pose proof (ArithmeticWorkerBodyRankOneOrigin.observed _ (up_parameters 2 N) (Succ (up 2 r)) (up 2 n) (up 2 D) (up 2 outer)
 (body (up 2 h)) (up 2 k) (binary TLam (up 2 Ann) (up 2 t)) (Var 1) (Var 0) (up 2 F) (up 2 A)
 (under _ _ _ PM) P (under _ _ _ PA) (under _ _ _ PY)) as same end.
 apply and_intro;[eapply left_equality;[eapply and_left;exact same|eapply and_left;exact result_pair]|
 eapply transitivity;[eapply and_right;exact result_pair|eapply and_right;exact same]].
Defined.

End ArithmeticWorkerBodyFunctionalArgument.
Print Assumptions ArithmeticWorkerBodyFunctionalArgument.construct.
Print Assumptions ArithmeticWorkerBodyFunctionalArgument.generated.
