(** Read the historical application row itself and match its computed
    classifier against the typing used by the next caller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticFusedZeroTypedApplication ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryInversion
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingFunctionality ArithmeticFusedBinderAssembly ArithmeticHereditaryFunctionality
 ArithmeticTypedSourceSubstitutionExposure ArithmeticTypedDestinationCarriers ArithmeticJointApplicationAssembly ArithmeticNormalizedProgram ArithmeticFusedReturnedSpine
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroInitialFrame ArithmeticFusedZeroTotality
 ArithmeticFusedReturnedOrigin ArithmeticHereditaryNormalSyntax.
Module ArithmeticFusedReturnedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation fact P op xs:=(ArithmeticHereditaryFacts.fact (worker_table P)(Succ(worker_bound P)) op xs).
Local Abbreviation point:=ArithmeticFusedZeroTypedApplication.point.
Local Abbreviation res P N Q B:=(ArithmeticTypedReplacementSyntax.result P Q B (worker_bound N)(worker_table N)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Theorem application G N q n ann t u v (M:derives G (conditions N)) (R:derives G (fact N Apply [Succ q;n;lam ann t;u;v])):
 derives G (fact N SubstituteForm [q;Zero;n;t;u;v]).
Proof.
 pose (W:=worker_bound N);pose (T:=worker_table N);pose (S:=syntax_table N);pose (d:=Succ(syntax_bound N));pose (args:=[Succ q;n;lam ann t;u;v]).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.apply_invert G TLam W S d T (Succ W) (Succ q) n (ArithmeticTreeCodes.pair_term ann t) u v (worker_model _ _ M) R)].
 split;[|exact tt]. unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticHereditaryFacts.fact_rename.
 match goal with |-derives (?I::?K) _=>pose (J:=I::K);pose (h:=here K I) end.
 pose (xs:=[Succ(Var 0);Var 1;lam (Var 2)(Var 3);Var 4;Var 5]).
 pose (obs:=ArithmeticRelativeHornArguments.argument J apply_beta S d T (Succ W) (slot Apply) xs args).
 pose proof (obs 0 eq_refl h) as e0;pose proof (obs 1 eq_refl h) as e1;pose proof (obs 2 eq_refl h) as e2;
 pose proof (obs 3 eq_refl h) as e3;pose proof (obs 4 eq_refl h) as e4.
 cbn [args xs nth] in e0,e1,e2,e3,e4;unfold up in e0,e2;rewrite ArithmeticBinaryConstructors.binary_rename in e2;cbn [rename_term] in e0.
 pose proof (imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _)) e0) as rank.
 pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e2) as body.
 pose proof (ArithmeticRelativeHornArguments.recursive_premise J apply_beta S d T (Succ W) (query Apply args) 0 (slot SubstituteForm)
 [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] ltac:(cbn;lia) eq_refl h) as row.
 eapply ArithmeticFactTransport.transport;[|exact row];eqs.
Qed.
Definition observed_point G P N Q J q k C n D E t A u V x Y
 (MN:derives G (conditions N)) (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (s:derives G (Le (syntax_bound Q)(syntax_bound J))) (h:derives G (Le (normal_bound Q)(normal_bound J)))
 (R:derives G (replaced N q n E t u)) (ty:derives G (typing J n D u V))
 (Z:derives G (point P N Q q k C n D E t A x Y)):derives G (replaced N q n E A V).
Proof.
 assert (eu:derives G (Eq x u)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N));[exact (ArithmeticFusedBinderAssembly.functional _ _ MN)|get Z|exact R]).
 pose proof (ArithmeticJointApplicationAssembly.normal_fact G Q J ArithmeticNormalizedProgram.Typing [n;D;x;Y] MQ MJ s h (ltac:(get Z))) as tx.
 assert (tu:derives G (typing J n D u Y)) by (eapply ArithmeticFactTransport.transport;[|exact tx];eqs).
 pose proof (ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ MJ)(normal_model _ _ MJ) tu ty) as eq.
 eapply ArithmeticFactTransport.transport;[|exact (ltac:(get Z):derives G (replaced N q n E A Y))];eqs.
Qed.
Theorem observed G P N Q J B q k C n D E t A u V (MN:derives G (conditions N)) (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (s:derives G (Le (syntax_bound Q)(syntax_bound J))) (h:derives G (Le (normal_bound Q)(normal_bound J)))
 (R:derives G (replaced N q n E t u)) (ty:derives G (typing J n D u V))
 (Z:derives G (res P N Q B q k C n D E t A)):derives G (replaced N q n E A V).
Proof.
 pose proof (push 2 B G _ MN) as mn;unfold raise in mn;rewrite conditions_rename in mn.
 pose proof (push 2 B G _ MQ) as mq;unfold raise in mq;rewrite conditions_rename in mq.
 pose proof (push 2 B G _ MJ) as mj;unfold raise in mj;rewrite conditions_rename in mj.
 pose proof (push 2 B G _ R) as rr;unfold raise in rr;rewrite replaced_rename in rr.
 pose proof (push 2 B G _ ty) as tt;unfold raise in tt;rewrite typing_rename in tt.
 eapply (eliminate 2 B);[|exact Z];unfold raise;rewrite replaced_rename.
 eapply (observed_point _ (up_parameters 2 P)(up_parameters 2 N)(up_parameters 2 Q)(up_parameters 2 J));
 [apply under;exact mn|apply under;exact mq|apply under;exact mj|apply under;exact (push 2 B G _ s)|apply under;exact (push 2 B G _ h)|apply under;exact rr|apply under;exact tt|apply here].
Qed.
Definition term_at G P N Q J q k C n D E t A u x V (MN:derives G (conditions N)) (MJ:derives G (conditions J))
 (s:derives G (Le (syntax_bound N)(syntax_bound J))) (w:derives G (Le (worker_bound N)(worker_bound J)))
 (R:derives G (replaced J q n E t u)) (Z:derives G (point P N Q q k C n D E t A x V)):derives G (replaced N q n E t u).
Proof.
 pose proof (ArithmeticTypedDestinationCarriers.worker G N J Replace [q;n;E;t;x] MN MJ s w (ltac:(get Z))) as in_J.
 assert (eq:derives G (Eq x u)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker J));[exact (ArithmeticFusedBinderAssembly.functional _ _ MJ)|exact in_J|exact R]).
 eapply ArithmeticFactTransport.transport;[|exact (ltac:(get Z):derives G (replaced N q n E t x))];eqs.
Qed.
Definition term_result G P N Q J B q k C n D E t A u (MN:derives G (conditions N)) (MJ:derives G (conditions J))
 (s:derives G (Le (syntax_bound N)(syntax_bound J))) (w:derives G (Le (worker_bound N)(worker_bound J)))
 (R:derives G (replaced J q n E t u)) (Z:derives G (res P N Q B q k C n D E t A)):derives G (replaced N q n E t u).
Proof.
 pose proof (push 2 B G _ MN) as mn;unfold raise in mn;rewrite conditions_rename in mn.
 pose proof (push 2 B G _ MJ) as mj;unfold raise in mj;rewrite conditions_rename in mj.
 pose proof (push 2 B G _ R) as rr;unfold raise in rr;rewrite replaced_rename in rr.
 eapply (eliminate 2 B);[|exact Z];unfold raise;rewrite replaced_rename.
 eapply (term_at _ (up_parameters 2 P)(up_parameters 2 N)(up_parameters 2 Q)(up_parameters 2 J));
 [apply under;exact mn|apply under;exact mj|apply under;exact (push 2 B G _ s)|apply under;exact (push 2 B G _ w)|apply under;exact rr|apply here].
Qed.
Local Abbreviation layout:=ArithmeticFusedZeroFrameProvider.layout.
Local Abbreviation term_model:=ArithmeticFusedZeroFrameSyntax.terminal.
Local Abbreviation dest:=ArithmeticFusedZeroFrameSyntax.destination.
Local Abbreviation lookup:=ArithmeticFusedReturnedOrigin.models.
Section Call.
Variables (G:list formula) (O S J:parameters) (w v:nat->term) (k C t T c j A arg ann body X Z I:term).
Let F:=layout O S w. Let N:=term_model F. Let Q:=dest F.
Hypothesis H:ArithmeticFusedReturnedOrigin.frame G O S w v k C.
Let M:=lookup H.
Hypothesis TY:derives G (typing O k C t T).
Hypothesis NO:derives G (ArithmeticHereditaryNormalSyntax.normal O k t).
Hypothesis ST:derives G (typing O k C T (sort c)).
Hypothesis NC:derives G (ArithmeticFusedBinderAssembly.grade O c j).
Hypothesis MJ:derives G (conditions J).
Hypothesis sw:derives G (Le (syntax_bound N)(syntax_bound J)).
Hypothesis ww:derives G (Le (worker_bound N)(worker_bound J)).
Hypothesis sq:derives G (Le (syntax_bound Q)(syntax_bound J)).
Hypothesis nq:derives G (Le (normal_bound Q)(normal_bound J)).
Hypothesis ID:derives G (fact J Identity [v 12;I]).
Hypothesis env:derives G (Eq (ext I arg)(v 14)).
Hypothesis prior:derives G (fact J Apply [Succ Zero;v 12;lam A t;arg;lam ann body]).
Hypothesis use:derives G (typing J (v 12)(v 13) (lam ann body)(pi X Z)).
Theorem follow:derives G (ArithmeticFusedReturnedOrigin.origin O Q k C (v 12)(v 13) t T j X Z).
Proof.
 pose proof (application _ _ _ _ _ _ _ _ MJ prior) as sf.
 pose proof (ArithmeticTypedSourceSubstitutionExposure.replace G (syntax_bound J)(worker_bound J)(syntax_table J)(worker_table J)
 Zero (v 12) I arg t (lam ann body) (original_model _ _ MJ)(worker_model _ _ MJ) ID sf) as r0.
 assert (rj:derives G (replaced J Zero (v 12)(v 14) t (lam ann body))) by (eapply ArithmeticFactTransport.transport;[|exact r0];eqs).
 pose proof (ArithmeticFusedZeroTotality.total G O S w M (ArithmeticFusedReturnedOrigin.supply H) v k C t T (ArithmeticFusedReturnedOrigin.bounded H) TY
 (ArithmeticFusedZeroInitialFrame.normalized G O S w M k t NO) (ArithmeticFusedReturnedOrigin.current H)) as out.
 pose proof (M ArithmeticFusedZeroFrameLeaves.terminal_model) as mn;pose proof (M ArithmeticFusedZeroFrameLeaves.destination_model) as mq.
 pose proof (term_result G (ArithmeticFusedZeroFrameSyntax.classes F) N Q J (ArithmeticFusedZeroFrameSyntax.width F) Zero k C (v 12)(v 13)(v 14) t T (lam ann body) mn MJ sw ww rj out) as rt.
 pose proof (observed G (ArithmeticFusedZeroFrameSyntax.classes F) N Q J (ArithmeticFusedZeroFrameSyntax.width F) Zero k C (v 12)(v 13)(v 14) t T (lam ann body)(pi X Z) mn mq MJ sq nq rt use out) as rc.
 exact (ArithmeticFusedReturnedSpine.follow G O S w v k C t T c j ann body X Z H TY NO ST NC rt rc).
Qed.
End Call.
End ArithmeticFusedReturnedApplication.
Print Assumptions ArithmeticFusedReturnedApplication.application.
Print Assumptions ArithmeticFusedReturnedApplication.observed.
Print Assumptions ArithmeticFusedReturnedApplication.follow.
