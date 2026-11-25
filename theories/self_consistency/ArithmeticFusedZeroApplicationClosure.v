(** Rank-zero dependent application with a single allowance for its scoped
    inputs, including the lifted environment. All computed sibling codes
    and the destination quotation follow internally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport
 ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironmentCarrier ArithmeticTypedReplacementSyntax ArithmeticReadbackImageSyntax ArithmeticBinaryConstructors
 ArithmeticNormalReadIdentity ArithmeticJointApplicationAssembly ArithmeticJointStructuralCases ArithmeticTypedApplication
 ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryTypingApplication ArithmeticFusedZeroApplication
 ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly ArithmeticFusedZeroHead
 ArithmeticNormalCallBounds ArithmeticScopeCarrier ArithmeticTypingNormality ArithmeticAuxiliaryScope ArithmeticSupportedLiftResult
 ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryNormal ArithmeticRawInterchangeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroApplicationRoom
 ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticQuoteOutputSyntax ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticStandardBetaBounds ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticArgumentPruning ArithmeticBoundedWorkerLimitActions.
Module ArithmeticFusedZeroApplicationClosure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticFusedZeroTypedApplication.ArithmeticFusedZeroTypedApplication
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula.
Definition capacity N:=ArithmeticElementaryNormalTypeNaturality.capacity N (fun _=>Zero).
Lemma capacity_rename N f:rename_term f (capacity N)=capacity (rename_parameters f N).
Proof. unfold capacity;rewrite ArithmeticElementaryNormalTypeNaturality.capacity_rename;reflexivity. Qed.
Definition up_source G P N op xs (MP:derives G (conditions P)) (MN:derives G (conditions N))
 (SX:derives G (Le (syntax_bound P) (syntax_bound N))) (NM:derives G (Le (normal_bound P) (normal_bound N)))
 (H:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) op xs)):
 derives G (ArithmeticNormalizedFacts.fact (normal_table N) (Succ (normal_bound N)) op xs).
Proof. exact (ArithmeticJointApplicationAssembly.normal_fact _ _ _ _ _ MP MN SX NM H). Defined.
Lemma both_rename n t f : rename_term f (ArithmeticNormalCallBounds.both_head n t)=
 ArithmeticNormalCallBounds.both_head (rename_term f n) (rename_term f t).
Proof. unfold ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;cbn [rename_term];rewrite !ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Local Ltac move_premise H :=
 let V:=fresh "lifted" in
 pose proof (renaming _ _ Datatypes.S H) as V;
 unfold point,grade,read in V;
 repeat first [rewrite conditions_rename in V|rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in V
 |rewrite ArithmeticHereditaryNormalSyntax.normal_rename in V|rewrite ArithmeticHereditaryNormalSyntax.environment_rename in V
 |rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename in V|rewrite ArithmeticSupportedLiftResult.shifted_rename in V
 |rewrite ArithmeticTypedReplacementSyntax.point_rename in V|rewrite ArithmeticNormalizedFacts.fact_rename in V|rewrite fact_rename in V
 |rewrite ArithmeticScopeCarrier.scope_limit_rename in V|rewrite both_rename in V
 |rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename in V|rewrite ArithmeticArgumentPruning.unary_rename in V
 |rewrite ArithmeticBinaryConstructors.binary_rename in V|rewrite capacity_rename in V
 |rewrite ArithmeticCallSyntax.invoke_rename in V|progress cbn [rename_formula rename_term map] in V];
 apply under;exact V.
Section Rule.
Context (G:list formula) (P S K N Q:parameters)
 (k C n D E Y f u A B Ctype s c du unormal a av b bv X TA' Z TB' F TF' U TU' V TV' allowance context_bound:term).
Let H:=ArithmeticFusedZeroApplicationRoom.size allowance.
Context (MP:derives G (conditions P)) (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (SP:derives G (Le (syntax_bound P) (syntax_bound N))) (NP:derives G (Le (normal_bound P) (normal_bound N)))
 (SN:derives G (Le (syntax_bound N) (syntax_bound Q))) (NN:derives G (Le (normal_bound N) (normal_bound Q)))
 (SC:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound P) (syntax_bound P))) (syntax_bound N)))
 (NC:derives G (Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound P) (syntax_bound P)) (Add (normal_bound P) (syntax_bound P))) (normal_bound N)))
 (Happ:derives G (ArithmeticHereditaryNormalSyntax.normal N k (binary TApp f u)))
 (TF:derives G (typing P k C f (binary TPi A B)))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (grade P a av)) (NB:derives G (grade P b bv))
 (input_arg:derives G (read P k u du unormal))
 (original_sub:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;unormal;B;s]))
 (original_read:derives G (read P k s c Ctype))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SE:derives G (scoped N n k E)) (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (SL:derives G (scoped N (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (PA:derives G (point S N Q Zero k C n D E A (unary TSort a) X TA'))
 (PB:derives G (point S N Q Zero (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) B (unary TSort b) Z TB'))
 (PF:derives G (point S N Q Zero k C n D E f (binary TPi A B) F TF'))
 (PU:derives G (point S N Q Zero k C n D E u A U TU'))
 (PC:derives G (point S N Q Zero k C n D E Ctype (unary TSort b) V TV'))
 (source_normal:derives G (ArithmeticHereditaryNormalSyntax.normal P k Ctype))
 (source_bound:derives G (Le (normal_bound P) allowance))
 (bapp:derives G (Le (binary TApp f u) allowance))
 (ctx:derives G (ArithmeticFusedZeroApplicationRoom.context allowance n k E))
 (lift_ctx:derives G (ArithmeticFusedZeroApplicationRoom.context allowance (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (dest_ctx:derives G (Le D context_bound))
 (RS:derives G (Le H (syntax_bound N))) (RW:derives G (Le H (worker_bound N)))
 (worker_room:derives G (Le (ArithmeticFusedZeroApplicationRoom.worker H) (worker_bound N)))
 (result_room:derives G (Le (ArithmeticFusedZeroApplicationRoom.normal (Add H context_bound)) (normal_bound Q)))
 (CS:derives G (Le (capacity N) (syntax_bound Q)))
 (CN:derives G (Le (capacity N) (normal_bound Q)))
 (QS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity H) (syntax_bound Q)))
 (QN:derives G (Le (ArithmeticFusedDomainQuotation.capacity H) (normal_bound Q)))
 (MS:derives G (conditions S)) (MK:derives G (conditions K))
 (SKs:derives G (Le (syntax_bound S) (syntax_bound K))) (SKn:derives G (Le (normal_bound S) (normal_bound K)))
 (NKs:derives G (Le (syntax_bound N) (syntax_bound K))) (NKn:derives G (Le (normal_bound N) (normal_bound K))).
Definition construct_in : derives G (And (point S N Q Zero k C n D E (binary TApp f u) Ctype (binary TApp F U) V)
 (And (Le (binary TApp F U) H) (Le V H))).
Proof.
 pose proof (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C f (binary TPi A B) SC NC
 (original_model _ _ MP) (original_model _ _ MN) (normal_model _ _ MP) (normal_model _ _ MN) TF) as NPi.
 pose proof (ArithmeticFusedZeroHead.children G N ArithmeticBinaryConstructors.PiNode k A B MN NPi) as AB.
 pose proof (ArithmeticFusedZeroHead.children G N ArithmeticBinaryConstructors.AppNode k f u MN Happ) as AU.
 pose proof (and_right _ _ _ AU) as nu.
 pose proof (ArithmeticFusedZeroHead.first _ _ ArithmeticBinaryConstructors.AppNode _ _ _ MN Happ) as nf.
 pose proof (up_source G P N ArithmeticNormalizedProgram.Normal [k;Ctype] MP MN SP NP source_normal) as nc.
 assert (bound_source:forall t:term,derives G (Le t (normal_bound P))->derives G (Le t allowance)) by
 (intros t ht;eapply transitive;[exact ht|exact source_bound]).
 assert (bpi:derives G (Le (binary TPi A B) allowance)) by
 (apply bound_source,ArithmeticDiscreteOrder.reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;f;binary TPi A B] 3 TF)).
 assert (bc:derives G (Le Ctype allowance)) by
 (apply bound_source,ArithmeticDiscreteOrder.reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;Ctype] 1 source_normal)).
 assert (ba:derives G (Le A allowance)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact bpi]).
 assert (bb:derives G (Le B allowance)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact bpi]).
 assert (bf:derives G (Le f allowance)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact bapp]).
 assert (bu:derives G (Le u allowance)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact bapp]).
 assert (extend:forall t,derives G (Le t allowance)->derives G (Le t H)) by
 (intros t bt;eapply transitive;[exact bt|apply ArithmeticFusedZeroApplicationRoom.data_cover]).
 assert (bN:derives G (Le n H)) by (apply extend;eapply and_left;exact ctx).
 assert (bE:derives G (Le E H)) by (apply extend;do 2 eapply and_right;exact ctx).
 pose proof (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN RS RW ctx bf nf SE (and_left _ _ _ PF)) as bF.
 pose proof (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN RS RW ctx bu nu SE (and_left _ _ _ PU)) as bU.
 pose proof (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN RS RW ctx bc nc SE (and_left _ _ _ PC)) as bV.
 pose proof (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN RS RW ctx ba (and_left _ _ _ AB) SE (and_left _ _ _ PA)) as bX.
 pose proof (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN RS RW lift_ctx bb (and_right _ _ _ AB) SL (and_left _ _ _ PB)) as bZ.
 pose proof (ArithmeticFusedZeroApplicationRoom.product _ N H _ _ _ _ _ _ worker_room bN bE (extend _ ba) (extend _ bb) bX bZ) as SPi.
 pose proof (ArithmeticFusedZeroApplicationRoom.application _ N H _ _ _ _ _ _ worker_room bN bE (extend _ bf) (extend _ bu) bF bU) as ops.
 assert (ST:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;binary TApp F U;V]) (normal_bound Q))).
 { eapply ArithmeticFusedZeroApplicationRoom.typing_head;[exact result_room| | | | |].
   - eapply transitive;[exact bN|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[exact dest_ctx|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact bF|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[exact bU|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[exact bV|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (CHu:derives G (Le (invoke Scope [k;u]) (syntax_bound N))) by
 (eapply ArithmeticScopeCarrier.head_bound;[eapply ArithmeticFusedZeroApplicationRoom.scope_room;exact RS|eapply and_left;eapply and_right;exact ctx|exact bu]).
 assert (CHb:derives G (Le (invoke Scope [Succ k;B]) (syntax_bound N))) by
 (eapply ArithmeticScopeCarrier.head_bound;[eapply ArithmeticFusedZeroApplicationRoom.scope_room;exact RS|eapply and_left;eapply and_right;exact lift_ctx|exact bb]).
 pose proof (and_left _ _ _ ops) as SB. pose proof (and_right _ _ _ ops) as SR.
 unfold ArithmeticFusedZeroApplicationRoom.replacement,ArithmeticHereditaryProgram.query in SPi,SR.
 unfold ArithmeticFusedZeroHead.application_head,ArithmeticHereditaryProgram.query in SB.
 unfold ArithmeticNormalizedProgram.query in ST.
 assert (out:derives G (point S N Q Zero k C n D E (binary TApp f u) Ctype (binary TApp F U) V)).
 { pose proof (ArithmeticFusedDomainQuotation.quote G Q H n U MQ QS QN bN bU (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PU))))) as ex.
   eapply ex_elim;[exact ex|]. unfold shift_formula,point;rewrite ArithmeticTypedReplacementSyntax.point_rename,!ArithmeticBinaryConstructors.binary_rename.
   eapply (ArithmeticFusedZeroTypedApplication.at_quote_in _ (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S K) (rename_parameters Datatypes.S N) (rename_parameters Datatypes.S Q)
      (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) (shift_term Y) (shift_term f) (shift_term u) (shift_term A) (shift_term B) (shift_term Ctype) (shift_term s) (shift_term c) (shift_term du) (shift_term unormal) (shift_term a) (shift_term av) (shift_term b) (shift_term bv) (shift_term X) (shift_term TA') (shift_term Z) (shift_term TB') (shift_term F) (shift_term TF') (shift_term U) (shift_term TU') (shift_term V) (shift_term TV') (Var 0));
   [move_premise MP|move_premise MN|move_premise MQ|move_premise SP|move_premise NP|move_premise SN|move_premise NN|move_premise SC|move_premise NC|move_premise Happ|move_premise TF|move_premise TA|move_premise TB|move_premise NA|move_premise NB|move_premise input_arg|move_premise original_sub|move_premise original_read|move_premise NE|move_premise SE|move_premise SH|move_premise SL|move_premise PA|move_premise PB|move_premise PF|move_premise PU|move_premise PC|move_premise CHu|move_premise CHb|move_premise SPi|move_premise SB|move_premise SR|move_premise ST|move_premise CS|move_premise CN|do 2 eapply and_right;apply here|move_premise MS|move_premise MK|move_premise SKs|move_premise SKn|move_premise NKs|move_premise NKn]. }
 apply and_intro;[exact out|apply and_intro;[|exact bV]].
 eapply (ArithmeticFusedZeroApplicationRoom.field _ N allowance _ _ _ _ _ MN RS RW ctx bapp);
 [exact Happ|exact SE|eapply and_left;exact out].
Defined.
End Rule.
Section OriginalRule.
Context (G:list formula) (P N Q:parameters)
 (k C n D E Y f u A B Ctype s c du unormal a av b bv X TA' Z TB' F TF' U TU' V TV' allowance context_bound:term).
Let H:=ArithmeticFusedZeroApplicationRoom.size allowance.
Context (MP:derives G (conditions P)) (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (SP:derives G (Le (syntax_bound P) (syntax_bound N))) (NP:derives G (Le (normal_bound P) (normal_bound N)))
 (SN:derives G (Le (syntax_bound N) (syntax_bound Q))) (NN:derives G (Le (normal_bound N) (normal_bound Q)))
 (SC:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound P) (syntax_bound P))) (syntax_bound N)))
 (NC:derives G (Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound P) (syntax_bound P)) (Add (normal_bound P) (syntax_bound P))) (normal_bound N)))
 (Happ:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (TF:derives G (typing P k C f (binary TPi A B)))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (grade P a av)) (NB:derives G (grade P b bv))
 (input_arg:derives G (read P k u du unormal))
 (original_sub:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;unormal;B;s]))
 (original_read:derives G (read P k s c Ctype))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (SE:derives G (scoped N n k E)) (SH:derives G (ArithmeticSupportedLiftResult.shifted N E Y))
 (SL:derives G (scoped N (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (PA:derives G (point P N Q Zero k C n D E A (unary TSort a) X TA'))
 (PB:derives G (point P N Q Zero (Succ k) (binary GExtend C A) (Succ n) (binary GExtend D X)
   (ArithmeticLiftedEnvironmentSyntax.lifted Y) B (unary TSort b) Z TB'))
 (PF:derives G (point P N Q Zero k C n D E f (binary TPi A B) F TF'))
 (PU:derives G (point P N Q Zero k C n D E u A U TU'))
 (PC:derives G (point P N Q Zero k C n D E Ctype (unary TSort b) V TV'))
 (source_normal:derives G (ArithmeticHereditaryNormalSyntax.normal P k Ctype))
 (source_bound:derives G (Le (normal_bound P) allowance))
 (ctx:derives G (ArithmeticFusedZeroApplicationRoom.context allowance n k E))
 (lift_ctx:derives G (ArithmeticFusedZeroApplicationRoom.context allowance (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (dest_ctx:derives G (Le D context_bound))
 (RS:derives G (Le H (syntax_bound N))) (RW:derives G (Le H (worker_bound N)))
 (worker_room:derives G (Le (ArithmeticFusedZeroApplicationRoom.worker H) (worker_bound N)))
 (result_room:derives G (Le (ArithmeticFusedZeroApplicationRoom.normal (Add H context_bound)) (normal_bound Q)))
 (CS:derives G (Le (capacity N) (syntax_bound Q)))
 (CN:derives G (Le (capacity N) (normal_bound Q)))
 (QS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity H) (syntax_bound Q)))
 (QN:derives G (Le (ArithmeticFusedDomainQuotation.capacity H) (normal_bound Q))).
Definition construct : derives G (And (point P N Q Zero k C n D E (binary TApp f u) Ctype (binary TApp F U) V)
 (And (Le (binary TApp F U) H) (Le V H))).
Proof.
 assert (bapp:derives G (Le (binary TApp f u) allowance)) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;
   exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)
    [k;binary TApp f u] 1 Happ)|exact source_bound]).
 exact (construct_in G P P N N Q k C n D E Y f u A B Ctype s c du unormal a av b bv X TA' Z TB' F TF' U TU' V TV' allowance context_bound
 MP MN MQ SP NP SN NN SC NC (up_source G P N ArithmeticNormalizedProgram.Normal _ MP MN SP NP Happ) TF TA TB NA NB input_arg original_sub original_read NE SE SH SL PA PB PF PU PC
 source_normal source_bound bapp ctx lift_ctx dest_ctx RS RW worker_room result_room CS CN QS QN
 MP MN SP NP (reflexive G _) (reflexive G _)).
Defined.
End OriginalRule.

End ArithmeticFusedZeroApplicationClosure.
Print Assumptions ArithmeticFusedZeroApplicationClosure.construct_in.
Print Assumptions ArithmeticFusedZeroApplicationClosure.construct.
