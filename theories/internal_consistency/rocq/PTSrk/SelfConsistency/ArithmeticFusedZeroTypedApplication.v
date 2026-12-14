(** Assemble the dependent application at rank zero. A single worker computes
    the children and the naturality square. The destination typing observer
    may be larger, so quoting the argument and checking its classifier does
    not impose a fixed-point condition on the worker's own carrier. *)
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
Module ArithmeticFusedZeroTypedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition point P N Q:=ArithmeticTypedReplacementSyntax.point P Q (worker_bound N) (worker_table N).
Definition grade P a i:=fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i].
Definition read P n t d u:=ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;t;d;u].
Definition change_source G P N Q r k C n D E t A u B (MP:derives G (conditions P)) (MN:derives G (conditions N))
 (SP:derives G (Le (syntax_bound P) (syntax_bound N))) (NP:derives G (Le (normal_bound P) (normal_bound N)))
 (H:derives G (point P N Q r k C n D E t A u B)):derives G (point N N Q r k C n D E t A u B).
Proof.
 apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|]].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact H|apply and_intro;[eapply and_left;do 3 eapply and_right;exact H|]].
 apply imp_intro,imp_intro;eapply ArithmeticTypedEnvironmentCarrier.class_inclusion;
 [apply under,under;exact MP|apply under,under;exact MN|apply under,under;exact SP|apply under,under;exact NP|].
 eapply imp_elim;[eapply imp_elim;[apply under,under;do 4 eapply and_right;exact H|apply under,here]|apply here].
Defined.
Definition at_sort G P N Q r k C n D E t a u V (MN:derives G (conditions N))
 (H:derives G (point P N Q r k C n D E t (unary TSort a) u V)):derives G (typing Q n D u (unary TSort a)).
Proof.
 eapply ArithmeticFusedBinderAssembly.typed_classifier;[apply symmetry;eapply (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker N));
 [exact (ArithmeticFusedBinderAssembly.functional _ _ MN)|eapply and_left;eapply and_right;exact H]|eapply and_left;do 2 eapply and_right;exact H].
Defined.
Definition source_scope G N n t (MN:derives G (conditions N)) (H:derives G (ArithmeticHereditaryNormalSyntax.normal N n t))
 (CH:derives G (Le (invoke Scope [n;t]) (syntax_bound N))):derives G (fact (syntax_table N) (Succ (syntax_bound N)) Scope [n;t]).
Proof. eapply (ArithmeticAuxiliaryScope.normal_scope G true);[apply reflexive|exact (original_model _ _ MN)|exact (original_model _ _ MN)|exact (normal_model _ _ MN)|exact H|exact CH]. Defined.
Definition args Q n k E Y B u s C Ubody U V c D F X a av b bv cert i:=match i with
 |0=>n|1=>k|2=>E|3=>Y|4=>B|5=>u|6=>s|7=>C|8=>Ubody|9=>U|10=>V|11=>c
 |12|13|14=>Zero|15=>syntax_bound Q|16=>syntax_table Q|17=>normal_bound Q|18=>normal_table Q
 |19=>D|20=>F|21=>X|22=>a|23=>av|24=>b|25=>bv|_=>cert end.
Definition move_origin G S K N Q r k C n D E t A u B (MS:derives G (conditions S)) (MK:derives G (conditions K))
 (SB:derives G (Le (syntax_bound S) (syntax_bound K))) (NB:derives G (Le (normal_bound S) (normal_bound K)))
 (H:derives G (point S N Q r k C n D E t A u B)):derives G (point K N Q r k C n D E t A u B).
Proof.
 apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|]].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact H|apply and_intro;[eapply and_left;do 3 eapply and_right;exact H|]].
 apply imp_intro,imp_intro;eapply ArithmeticTypedEnvironmentCarrier.class_inclusion;
 [apply under,under;exact MS|apply under,under;exact MK|apply under,under;exact SB|apply under,under;exact NB|].
 eapply imp_elim;[eapply imp_elim;[apply under,under;do 4 eapply and_right;exact H|apply under,here]|apply here].
Defined.
Section Rule.
Context (G:list formula) (P S K N Q:parameters)
 (k C n D E Y f u A B Ctype s c du unormal a av b bv X TA' Z TB' F TF' U TU' V TV' cert:term).
Let p:=args Q n k E Y B u s Ctype Z U V c D F X a av b bv cert.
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
 (CHu:derives G (Le (invoke Scope [k;u]) (syntax_bound N)))
 (CHb:derives G (Le (invoke Scope [Succ k;B]) (syntax_bound N)))
 (SPi:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Zero;n;E;binary TPi A B;binary TPi X Z]) (worker_bound N)))
 (SB:derives G (Le (ArithmeticFusedZeroHead.application_head N Zero n F U) (worker_bound N)))
 (SR:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Zero;n;E;binary TApp f u;binary TApp F U]) (worker_bound N)))
 (ST:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;binary TApp F U;V]) (normal_bound Q)))
 (CS:derives G (Le (ArithmeticElementaryNormalTypeNaturality.capacity N p) (syntax_bound Q)))
 (CN:derives G (Le (ArithmeticElementaryNormalTypeNaturality.capacity N p) (normal_bound Q)))
 (QU:derives G (read Q n U cert U))
 (MS:derives G (conditions S)) (MK:derives G (conditions K))
 (SKs:derives G (Le (syntax_bound S) (syntax_bound K))) (SKn:derives G (Le (normal_bound S) (normal_bound K)))
 (NKs:derives G (Le (syntax_bound N) (syntax_bound K))) (NKn:derives G (Le (normal_bound N) (normal_bound K))).
Definition at_quote_in : derives G (point S N Q Zero k C n D E (binary TApp f u) Ctype (binary TApp F U) V).
Proof.
 pose proof (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C f (binary TPi A B) SC NC
 (original_model _ _ MP) (original_model _ _ MN) (normal_model _ _ MP) (normal_model _ _ MN) TF) as NPi.
 pose proof (ArithmeticFusedZeroHead.children G N ArithmeticBinaryConstructors.PiNode k A B MN NPi) as AB.
 pose proof (and_left _ _ _ AB) as nA. pose proof (and_right _ _ _ AB) as nB.
 pose proof (ArithmeticFusedZeroHead.children G N ArithmeticBinaryConstructors.AppNode k f u MN Happ) as FU.
 pose proof (and_right _ _ _ FU) as nuN.
 pose proof (ArithmeticJointApplicationAssembly.normal_fact G P N ArithmeticNormalizedProgram.ReadN _ MP MN SP NP input_arg) as arg_read.
 pose proof (ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ k u du unormal (normal_model _ _ MN) nuN arg_read) as EU.
 pose proof (ArithmeticTypedEnvironmentCarrier.typing_inclusion G P N _ _ _ _ MP MN SP NP TA) as ta.
 pose proof (ArithmeticTypedEnvironmentCarrier.typing_inclusion G P N _ _ _ _ MP MN SP NP TB) as tb.
 pose proof (ArithmeticJointStructuralCases.original_fact G P N Natural [a;av] MP MN SP NA) as na.
 pose proof (ArithmeticJointStructuralCases.original_fact G P N Natural [b;bv] MP MN SP NB) as nb.
 pose proof (ArithmeticFusedZeroApplication.reduce G K N Q k C f u A B a av b bv n D E F TF' U TU'
   MK MN (ArithmeticJointApplicationAssembly.normal_fact G N K ArithmeticNormalizedProgram.Normal _ MN MK NKs NKn Happ)
   (ArithmeticJointApplicationAssembly.normal_fact G N K ArithmeticNormalizedProgram.Normal [k;A] MN MK NKs NKn nA)
   (ArithmeticTypedEnvironmentCarrier.typing_inclusion G N K _ _ _ _ MN MK NKs NKn ta)
   (ArithmeticTypedEnvironmentCarrier.typing_inclusion G N K _ _ _ _ MN MK NKs NKn tb)
   (ArithmeticJointStructuralCases.original_fact G N K Natural _ MN MK NKs na)
   (ArithmeticJointStructuralCases.original_fact G N K Natural _ MN MK NKs nb) NE
   (move_origin _ S K N Q _ _ _ _ _ _ _ _ _ _ MS MK SKs SKn PF)
   (move_origin _ S K N Q _ _ _ _ _ _ _ _ _ _ MS MK SKs SKn PU) SB SR) as operation.
 assert (rp:derives G (replaced N Zero n E (binary TPi A B) (binary TPi X Z))) by
 (eapply ArithmeticHereditaryConstructors.replace_product;[exact (worker_model _ _ MN)|eapply and_left;exact PA|exact SH|eapply and_left;exact PB|exact SPi]).
 assert (tyf:derives G (typing Q n D F (binary TPi X Z))) by
 (eapply ArithmeticFusedBinderAssembly.typed_classifier;[eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N));
 [exact (ArithmeticFusedBinderAssembly.functional _ _ MN)|eapply and_left;eapply and_right;exact PF|exact rp]|eapply and_left;do 2 eapply and_right;exact PF]).
 assert (tyu:derives G (typing Q n D U X)) by
 (eapply ArithmeticFusedBinderAssembly.typed_classifier;[eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N));
 [exact (ArithmeticFusedBinderAssembly.functional _ _ MN)|eapply and_left;eapply and_right;exact PU|eapply and_left;exact PA]|eapply and_left;do 2 eapply and_right;exact PU]).
 assert (sub:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Substitute [Zero;u;B;s])).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticJointStructuralCases.original_fact G P N Substitute _ MP MN SP original_sub)].
 split;[apply eq_reflexivity|split;[apply symmetry;exact EU|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 assert (naturality:derives G (ArithmeticElementaryNormalTypeNaturality.inputs N p)).
 { apply and_intro;[exact MN|apply and_intro;[exact nB|apply and_intro;[exact nuN|]]].
   apply and_intro;[exact NE|apply and_intro;[exact SE|apply and_intro;[exact SL|apply and_intro;[exact SH|]]]].
   apply and_intro;[exact (source_scope G N k u MN nuN CHu)|apply and_intro;[exact (source_scope G N (Succ k) B MN nB CHb)|]].
   apply and_intro;[exact sub|apply and_intro;[exact (ArithmeticJointApplicationAssembly.normal_fact G P N ArithmeticNormalizedProgram.ReadN _ MP MN SP NP original_read)|]].
   apply and_intro;[eapply and_left;exact PB|apply and_intro;[eapply and_left;exact PU|apply and_intro;[eapply and_left;exact PC|]]].
   apply and_intro;[exact (original_model _ _ MQ)|apply and_intro;[exact (normal_model _ _ MQ)|apply and_intro;assumption]]. }
 assert (prems:derives G (ArithmeticElementaryTypingApplication.data p)).
 { apply and_intro;[exact tyf|apply and_intro;[exact tyu|apply and_intro;[exact (at_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN PA)|]]].
   apply and_intro;[exact (at_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN PB)|apply and_intro;[exact (at_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN PC)|]].
   apply and_intro;[eapply and_left;do 3 eapply and_right;exact PC|apply and_intro;[exact QU|]].
   apply and_intro;[exact (ArithmeticJointStructuralCases.original_fact G N Q Natural _ MN MQ SN na)|apply and_intro;[exact (ArithmeticJointStructuralCases.original_fact G N Q Natural _ MN MQ SN nb)|exact ST]]. }
 apply and_intro;[eapply and_right;exact operation|apply and_intro;[eapply and_left;exact PC|apply and_intro]].
 - exact (ArithmeticElementaryTypingApplication.construct G N p naturality prems).
 - apply and_intro.
   + exact (ArithmeticJointStructuralCases.normal_output G N Q Zero n E (binary TApp f u) (binary TApp F U)
        MN MQ SN NN NE (and_right _ _ _ operation)).
   + apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedApplication.not_lambda|apply here].
Defined.
End Rule.
Section OriginalRule.
Context (G:list formula) (P N Q:parameters)
 (k C n D E Y f u A B Ctype s c du unormal a av b bv X TA' Z TB' F TF' U TU' V TV' cert:term).
Let p:=args Q n k E Y B u s Ctype Z U V c D F X a av b bv cert.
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
 (CHu:derives G (Le (invoke Scope [k;u]) (syntax_bound N)))
 (CHb:derives G (Le (invoke Scope [Succ k;B]) (syntax_bound N)))
 (SPi:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Zero;n;E;binary TPi A B;binary TPi X Z]) (worker_bound N)))
 (SB:derives G (Le (ArithmeticFusedZeroHead.application_head N Zero n F U) (worker_bound N)))
 (SR:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Zero;n;E;binary TApp f u;binary TApp F U]) (worker_bound N)))
 (ST:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;binary TApp F U;V]) (normal_bound Q)))
 (CS:derives G (Le (ArithmeticElementaryNormalTypeNaturality.capacity N p) (syntax_bound Q)))
 (CN:derives G (Le (ArithmeticElementaryNormalTypeNaturality.capacity N p) (normal_bound Q)))
 (QU:derives G (read Q n U cert U)).
Definition at_quote : derives G (point P N Q Zero k C n D E (binary TApp f u) Ctype (binary TApp F U) V).
Proof.
 exact (at_quote_in G P P N N Q k C n D E Y f u A B Ctype s c du unormal a av b bv X TA' Z TB' F TF' U TU' V TV' cert
 MP MN MQ SP NP SN NN SC NC (ArithmeticJointApplicationAssembly.normal_fact G P N ArithmeticNormalizedProgram.Normal _ MP MN SP NP Happ) TF TA TB NA NB input_arg original_sub original_read NE SE SH SL PA PB PF PU PC
 CHu CHb SPi SB SR ST CS CN QU MP MN SP NP (reflexive G _) (reflexive G _)).
Defined.
End OriginalRule.

End ArithmeticFusedZeroTypedApplication.
Print Assumptions ArithmeticFusedZeroTypedApplication.at_quote_in.
Print Assumptions ArithmeticFusedZeroTypedApplication.at_quote.
