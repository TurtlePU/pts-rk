(** Plug the selected real application histories into both literal local
    source clauses, including their graded conclusions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticTypedSourcePackets
 ArithmeticSourceApplicationDeclarationOrigin ArithmeticSourceApplicationSelection ArithmeticSourceApplicationDirect ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceApplicationChildren
 ArithmeticTypedSourceGradedApplicationWindow ArithmeticSourceLocations ArithmeticHereditaryNormalSetup ArithmeticWorkerTransportNeutral.
Module ArithmeticSourceApplicationEndpointRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term).
Local Abbreviation basis:=ArithmeticSourceApplicationSelection.basis.
Local Abbreviation result:=ArithmeticSourceApplicationDirect.result.
Local Abbreviation variant:=ArithmeticTypedSourceApplicationCases.variant.
Local Abbreviation alternatives:=ArithmeticTypedSourceApplicationCases.alternatives.
Local Abbreviation endpoints:=ArithmeticSourceApplicationSelection.endpoints.
Local Abbreviation bound:=ArithmeticTypedSourcePackets.bound.
Definition under_basis G X b e mid stop r d z C p s (B:basis G b e mid stop r d z C p s):basis (X::G) b e mid stop r d z C p s.
Proof. destruct B as [ce se fu la ro co su pr origin];constructor;try (apply under;assumption).
 destruct origin as [c ctx bounds paid pref];eapply (ArithmeticSourceApplicationDeclarationOrigin.Origin _ _ _ _ _ _ c);apply under;assumption. Defined.
Definition choose G b e mid stop r d z C p s k (B:basis G b e mid stop r d z C p s) (H:derives G (variant (at_model mid) p k)) (T:endpoints):
 derives G (result (at_model stop) p s d).
Proof.
 eapply (eliminate 18 _);[|exact H];unfold raise;rewrite ArithmeticSourceApplicationDirect.result_ren,at_model_rename.
 match goal with |-derives (?A::?K) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 18 (bound (at_model mid)) G A) as m;pose proof (here K A) as h end.
 pose proof (ArithmeticSourceApplicationSelection.lift _ _ _ _ _ _ _ _ _ _ _ _ _ m B) as bb.
 set (f:=fun i=>18+i).
 assert (eqm:up_parameters 18 (at_model mid)=at_model (moved f mid)) by (apply at_model_rename).
 rewrite eqm in h;eapply (ArithmeticSourceApplicationSelection.select _ _ _ _ _ _ _ _ _ _ Var _ k);[exact bb|exact h|exact T].
Defined.
Definition disjoin G A B Z (L:derives G (Imp A Z)) (R:derives G (Imp B Z)):derives G (Imp (Or A B) Z).
Proof. apply imp_intro;eapply or_elim;[apply here|eapply imp_elim;[do 2 apply under;exact L|apply here]|eapply imp_elim;[do 2 apply under;exact R|apply here]]. Defined.
Definition all_modes G b e mid stop r d z C p s (B:basis G b e mid stop r d z C p s) (H:derives G (alternatives (at_model mid) p)) (T:endpoints):
 derives G (result (at_model stop) p s d).
Proof.
 assert (one:forall k, derives G (Imp (variant (at_model mid) p k)(result (at_model stop) p s d))).
 { intro k;apply imp_intro;eapply choose;[exact (under_basis _ _ _ _ _ _ _ _ _ _ _ _ B)|apply here|exact T]. }
 eapply imp_elim;[|exact H];unfold alternatives;repeat first [apply one|apply disjoin].
Defined.
Definition direct (T:endpoints):ArithmeticTypedSourceGradedApplicationWindow.direct.
Proof.
 intros G b e first mid stop i d c r z C p s M room seg beg paid last ei em wall rest raw code0 src px cf cu ef eu access gd.
 pose proof (ArithmeticSourceApplicationSelection.input _ _ _ paid) as MP.
 eapply (all_modes _ b e mid stop r d z C p s);[constructor;try assumption|eapply ArithmeticTypedSourceApplicationCases.split;[exact MP|eapply ArithmeticTypedSourceApplicationChildren.equality;[exact MP|exact ef|exact eu]]|exact T].
 eapply ArithmeticSourceApplicationDeclarationOrigin.build;[exact M|exact seg|exact beg|exact paid|exact ei|exact em|exact src|exact px|exact access].
Defined.
Definition application (P:endpoints):=ArithmeticTypedSourceGradedApplicationWindow.rule_application_with (direct P).
Definition equality (P:endpoints):=ArithmeticTypedSourceGradedApplicationWindow.rule_application_equality_with (direct P).
End ArithmeticSourceApplicationEndpointRules.
Print Assumptions ArithmeticSourceApplicationEndpointRules.application.
Print Assumptions ArithmeticSourceApplicationEndpointRules.equality.
