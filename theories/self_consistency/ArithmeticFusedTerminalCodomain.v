(** Recover the dependent result of an actual captured neutral application in
    the fixed target prefix's source tables. The raw term and its readback
    certificate are constructed from the original typing row and three compact
    replacement traces, before the terminal context is chosen. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticArgumentPruning
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticTypedModelSyntax ArithmeticLiftedEnvironmentSyntax
 ArithmeticSupportedLiftResult ArithmeticWorkerConstructionSetup ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions
 ArithmeticFusedZeroHead ArithmeticFusedZeroTypedApplication ArithmeticJointApplicationAssembly ArithmeticJointStructuralCases
 ArithmeticTypingNormality ArithmeticNormalReadIdentity ArithmeticScopeCarrier ArithmeticFusedZeroModelChoice
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow
 ArithmeticFusedFutureCompactChoice ArithmeticFusedCapturedCall ArithmeticFusedCapturedIndexCall ArithmeticFusedCapturedPrefix ArithmeticFusedClosureEnvironment ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier
 ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryNaturalityResult ArithmeticFusedTerminalCodomainRoom ArithmeticFusedTerminalCodomainLift.
Module ArithmeticFusedTerminalCodomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (E.worker s)).
Local Abbreviation terminal s:=(ArithmeticFusedReentryCarrier.terminal (ArithmeticFusedCapturedNumerics.carrier s)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nml:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation env_nf:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation scope:=ArithmeticTypedEnvironmentSyntax.scoped.
Local Abbreviation shifted:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation replace:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation read:=ArithmeticFusedZeroTypedApplication.read.
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in field z].

Definition premises O k C f u A B b Ctype raw cert du quoted:=
 And (ty O k C f (pi A B)) (And (ty O (Succ k) (ext C A) B (sort b))
 (And (read O k u du quoted)
 (And (fact (syntax_table O) (Succ (syntax_bound O)) Substitute [Zero;quoted;B;raw]) (read O k raw cert Ctype)))).
Definition row from_type O k C f u A B b Ctype raw cert du quoted witness:=
 And (ArithmeticFusedCapturedCall.normal_reason from_type O k C (app f u) witness)
 (premises O k C f u A B b Ctype raw cert du quoted).
Lemma row_ren from_type O k C f u A B b Ctype raw cert du quoted witness g:
 rename_formula g (row from_type O k C f u A B b Ctype raw cert du quoted witness)=
 row from_type (rename_parameters g O) (rn g k) (rn g C) (rn g f) (rn g u) (rn g A) (rn g B)
 (rn g b) (rn g Ctype) (rn g raw) (rn g cert) (rn g du) (rn g quoted) (rn g witness).
Proof. unfold row,premises,read;cbn [rename_formula];rewrite ArithmeticFusedCapturedCall.normal_reason_ren,
 !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticNormalizedFacts.fact_rename,fact_rename;
 cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition traces S n k Env Y B u Ctype Z U V:=And (env_nf S n Env) (And (scope S n k Env)
 (And (shifted S Env Y)
 (And (replace S Zero (Succ n) (lift Y) B Z) (And (replace S Zero n Env u U) (replace S Zero n Env Ctype V))))).
Lemma traces_ren S n k Env Y B u Ctype Z U V g:rename_formula g (traces S n k Env Y B u Ctype Z U V)=
 traces (rename_parameters g S) (rn g n) (rn g k) (rn g Env) (rn g Y) (rn g B) (rn g u)
 (rn g Ctype) (rn g Z) (rn g U) (rn g V).
Proof. unfold traces;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.environment_rename,
 !ArithmeticTypedEnvironmentSyntax.scoped_rename,ArithmeticSupportedLiftResult.shifted_rename,
 !ArithmeticTypedEnvironmentSyntax.replaced_rename,!ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Definition result P0 n U Z V:=ArithmeticElementaryNaturalityResult.result
 (P.src_bound P0) (P.src_original P0) (P.src_bound P0) (P.src_aux P0) n U Z V.
Lemma result_ren P0 n U Z V g:rename_formula g (result P0 n U Z V)=
 result (P.rename_parameters g P0) (rn g n) (rn g U) (rn g Z) (rn g V).
Proof. unfold result;rewrite ArithmeticElementaryNaturalityResult.result_rename;reflexivity. Qed.
Definition args P0 n k Env Y B u raw Ctype Z U V c i:=match i with
 |0=>n|1=>k|2=>Env|3=>Y|4=>B|5=>u|6=>raw|7=>Ctype|8=>Z|9=>U|10=>V|11=>c
 |15|17=>P.src_bound P0|16=>P.src_original P0|18=>P.src_aux P0|_=>Zero end.
Section Models.
Context (G:list formula) (s:E.setup) (O:parameters) (from_type:bool)
 (n k C Env Y f u A B b Ctype raw cert du quoted witness Z U V:term)
 (MO:derives G (conditions O)) (MK:derives G (conditions (K s)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (E.target s)))
 (small:derives G (Le (ArithmeticFusedZeroSelection.old O) (E.width s)))
 (old:derives G (row from_type O k C f u A B b Ctype raw cert du quoted witness))
 (ev:derives G (traces (K s) n k Env Y B u Ctype Z U V)).
Context (R T W I:term) (MT:derives G (ArithmeticTypedModelSyntax.point (terminal s) R T W I)).
Let N:=ArithmeticTypedModelSyntax.instance (terminal s) R T W I.
Let MN:derives G (conditions N):=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ MT.
Let p:=args (E.target s) n k Env Y B u raw Ctype Z U V cert.
Let so:derives G (Le (syntax_bound O) (syntax_bound N)).
Proof. eapply transitive;[exact (ArithmeticFusedTerminalCodomainRoom.origin_syntax G s O small)|].
 eapply transitive;[apply ArithmeticFusedTerminalCodomainRoom.carrier_terminal|apply ArithmeticTypedModelSyntax.syntax_cover]. Defined.
Let no:derives G (Le (normal_bound O) (normal_bound N)).
Proof. eapply transitive;[exact (ArithmeticFusedTerminalCodomainRoom.origin_normal G s O small)|].
 eapply transitive;[apply ArithmeticFusedTerminalCodomainRoom.carrier_terminal|apply ArithmeticTypedModelSyntax.normal_cover]. Defined.
Let hs:=ArithmeticFusedTerminalCodomainRoom.scope_head G s R T W I O small.
Let hn:=ArithmeticFusedTerminalCodomainRoom.normal_head G s R T W I O small.
Let ks:=ArithmeticFusedTerminalCodomainRoom.compact_syntax G s R T W I.
Let kw:=ArithmeticFusedTerminalCodomainRoom.compact_worker G s R T W I.
Local Ltac transfer_worker op xs:=apply (ArithmeticTypedDestinationCarriers.worker G (K s) N op xs MK MN ks kw);field ev.
Definition at_models:derives G (result (E.target s) n U Z V).
Proof.
 assert (np:derives G (nml N k (pi A B))) by
 (eapply ArithmeticTypingNormality.type_normal;[exact hs|exact hn|exact (original_model _ _ MO)|exact (original_model _ _ MN)|
 exact (normal_model _ _ MO)|exact (normal_model _ _ MN)|field old]).
 assert (na:derives G (nml N k (app f u))).
 { destruct from_type.
   - eapply (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C witness (app f u));[exact hs|exact hn|exact (original_model _ _ MO)|
     exact (original_model _ _ MN)|exact (normal_model _ _ MO)|exact (normal_model _ _ MN)|exact (and_left _ _ _ old)].
   - exact (ArithmeticJointApplicationAssembly.normal_fact G O N ArithmeticNormalizedProgram.Normal _ MO MN so no (and_left _ _ _ old)). }
 pose proof (and_right _ _ _ (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.PiNode _ _ _ MN np)) as nb.
 pose proof (and_right _ _ _ (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.AppNode _ _ _ MN na)) as nu.
 assert (ar:derives G (read O k u du quoted)) by (field old).
 assert (bt:derives G (ty O (Succ k) (ext C A) B (sort b))) by (field old).
 pose proof (ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ k u du quoted (normal_model _ _ MN) nu
   (ArithmeticJointApplicationAssembly.normal_fact G O N ArithmeticNormalizedProgram.ReadN _ MO MN so no ar)) as eq.
 assert (sub:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Substitute [Zero;u;B;raw])).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticJointStructuralCases.original_fact G O N Substitute [Zero;quoted;B;raw] MO MN so ltac:(field old))].
   split;[apply eq_reflexivity|split;[apply symmetry;exact eq|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 apply (ArithmeticElementaryNaturalityResult.construct G N p).
 apply and_intro;[exact MN|apply and_intro;[exact nb|apply and_intro;[exact nu|]]].
 apply and_intro;[eapply (ArithmeticTypedDestinationCarriers.normal_environment G (K s) N n Env MK MN ks);
   [apply ArithmeticFusedTerminalCodomainRoom.compact_normal|apply ArithmeticFusedTerminalCodomainRoom.compact_entry|field ev]|].
 apply and_intro;[transfer_worker ArithmeticHereditaryProgram.EnvScope [n;k;Env]|].
 apply and_intro.
 { apply (ArithmeticFusedTerminalCodomainLift.extension G s R T W I n k Env Y B Z MK MN);
   try solve [field ev].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
     [Succ k;ext C A;B;sort b] 0 bt)|exact (ArithmeticFusedTerminalCodomainRoom.origin_normal G s O small)]. }
 apply and_intro;[transfer_worker ArithmeticHereditaryProgram.EnvShift [Env;Y]|].
 assert (vs:forall z,derives G (Le z (normal_bound O))->derives G (Le z (Add (normal_bound O) (syntax_bound O)))).
 { intros z hz;eapply transitive;[exact hz|apply ArithmeticAdditionCancellation.extend_right]. }
 apply and_intro.
 - eapply (ArithmeticFusedZeroTypedApplication.source_scope G N k u MN nu).
   eapply ArithmeticScopeCarrier.head_bound;[exact hs|apply vs,ArithmeticDiscreteOrder.reflects|apply vs,ArithmeticDiscreteOrder.reflects].
   + exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [k;u;du;quoted] 0 ar).
   + exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [k;u;du;quoted] 1 ar).
 - apply and_intro.
   + eapply (ArithmeticFusedZeroTypedApplication.source_scope G N (Succ k) B MN nb).
     eapply ArithmeticScopeCarrier.head_bound;[exact hs|apply vs,ArithmeticDiscreteOrder.reflects|apply vs,ArithmeticDiscreteOrder.reflects].
     * exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ k;ext C A;B;sort b] 0 bt).
     * exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ k;ext C A;B;sort b] 2 bt).
   + apply and_intro;[exact sub|apply and_intro];[apply (ArithmeticJointApplicationAssembly.normal_fact G O N ArithmeticNormalizedProgram.ReadN _ MO MN so no);field old|].
 apply and_intro;[transfer_worker ArithmeticHereditaryProgram.Replace [Zero;Succ n;lift Y;B;Z]|].
 apply and_intro;[transfer_worker ArithmeticHereditaryProgram.Replace [Zero;n;Env;u;U]|].
 apply and_intro;[transfer_worker ArithmeticHereditaryProgram.Replace [Zero;n;Env;Ctype;V]|].
 apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ _ MP)|apply and_intro;
 [exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ MP)|apply and_intro;apply ArithmeticFusedTerminalCodomainRoom.destination]].
Defined.
End Models.
Definition square G s O from_type n k C Env Y f u A B b Ctype raw cert du quoted witness Z U V
 (MO:derives G (conditions O)) (MK:derives G (conditions (K s)))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (E.target s)))
 (small:derives G (Le (ArithmeticFusedZeroSelection.old O) (E.width s)))
 (old:derives G (row from_type O k C f u A B b Ctype raw cert du quoted witness))
 (ev:derives G (traces (K s) n k Env Y B u Ctype Z U V)):derives G (result (E.target s) n U Z V).
Proof.
 apply (ArithmeticFusedZeroModelChoice.typed G (terminal s) (result (E.target s) n U Z V)).
 intros D g mv R T W I MT bounds.
 rewrite result_ren,E.target_ren.
 pose proof (mv _ MO) as om;rewrite conditions_rename in om.
 pose proof (mv _ MK) as km;rewrite conditions_rename in km.
 pose proof (mv _ MP) as pm;rewrite ArithmeticTypingOffsetSetup.conditions_rename,E.target_ren in pm.
 pose proof (mv _ small) as size;cbn [rename_formula] in size;rewrite ArithmeticFusedZeroSelectionActions.old_ren in size.
 pose proof (mv _ old) as original;rewrite row_ren in original.
 pose proof (mv _ ev) as rep;rewrite traces_ren in rep.
 rewrite ArithmeticFusedReentryCarrier.terminal_ren,ArithmeticFusedCapturedNumerics.carrier_ren in MT.
 exact (at_models D (E.move_setup g s) (rename_parameters g O) from_type
 (rn g n) (rn g k) (rn g C) (rn g Env) (rn g Y) (rn g f) (rn g u) (rn g A) (rn g B)
 (rn g b) (rn g Ctype) (rn g raw) (rn g cert) (rn g du) (rn g quoted) (rn g witness) (rn g Z) (rn g U) (rn g V)
 om km pm size original rep R T W I MT).
Defined.
Definition from_call G s v O S0 from_type q k C Env Y f u A B b Ctype raw cert du quoted witness Z U V
 (call:derives G (ArithmeticFusedCapturedIndexCall.inputs from_type witness O S0 s v q k C Env (app f u) Ctype))
 (old:derives G (premises O k C f u A B b Ctype raw cert du quoted))
 (sh:derives G (shifted (K s) Env Y))
 (body:derives G (replace (K s) Zero (Succ (E.depth v)) (lift Y) B Z))
 (arg:derives G (replace (K s) Zero (E.depth v) Env u U))
 (classifier:derives G (replace (K s) Zero (E.depth v) Env Ctype V)):
 derives G (result (E.target s) (E.depth v) U Z V).
Proof.
 assert (start:derives G (E.start s v)) by (field call).
 assert (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (E.maps s) (E.worker s) (E.width s) (E.duration s))) by (field call).
 assert (st:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 (ArithmeticFusedCapturedPrefix.target s v)
   (K s) (E.bound s) q k C (E.depth v) (E.context v) Env)) by (field call).
 pose proof (and_left _ _ _ (and_right _ _ _ st)) as environment.
 apply (square G s O from_type (E.depth v) k C Env Y f u A B b Ctype raw cert du quoted witness Z U V).
 - field call.
 - apply ArithmeticWorkerConstructionSetup.source_conditions;exact (and_left _ _ _ (and_right _ _ _ fund)).
 - exact (ArithmeticFusedFutureWindow.prefix _ _ _ start).
 - field call.
 - apply and_intro;[field call|exact old].
 - apply and_intro;[field environment|apply and_intro;[field environment|apply and_intro;[exact sh|
   apply and_intro;[exact body|apply and_intro;assumption]]]].
Defined.
End ArithmeticFusedTerminalCodomain.
Print Assumptions ArithmeticFusedTerminalCodomain.from_call.
