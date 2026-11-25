(** Typing re-entry for a contraction returning its argument. Inversion at the
    terminal lambda forces the dependent codomain to be the weakening of the
    argument type. Cancellation determines the actual classifier readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallCongruence ArithmeticNormalViews
 ArithmeticTypedLambdaBody ArithmeticSelectedVariableClassifier ArithmeticShiftCancellation ArithmeticNormalReadIdentity ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticNeutralClassifierReadback
 ArithmeticVariableIndexObservation ArithmeticParallelHistorySortAgreement ArithmeticNeutralLiteralEndpoint ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticCapturedArgumentEndpoint ArithmeticCapturedVariableHistory
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticApplicationResidualCases.
Module ArithmeticCapturedIdentityTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation smaller:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation receipt Q n a B z:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a B z).
Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw Q t xs:=(ArithmeticCheckerFacts.fact (syntax_table Q)(Succ(syntax_bound Q)) t xs).
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation capture:=ArithmeticApplicationResidualCases.capture.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in get u].
Local Ltac near H:=first [get H|let u:=constr:(and_left _ _ _ H) in get u|let u:=constr:(and_right _ _ _ H) in near u].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition numeric G Q W R n D name B (M:derives G (conditions Q))(P:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (N:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [name;Zero]))(T:derives G (ty Q n D (var name) B)):derives G (raw Q Natural [name;Zero]).
Proof.
 eapply ArithmeticVariableIndexObservation.observe;[exact M|exact T|];intros J f i mv n0;rewrite ArithmeticCheckerFacts.fact_rename.
 pose proof (mv _ P) as pp;rewrite ArithmeticCheckerFacts.model_rename in pp.
 pose proof (mv _ M) as md;rewrite conditions_rename in md.
 pose proof (mv _ N) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn.
 pose proof (ArithmeticParallelHistorySortAgreement.number J _ _ _ _ (rn f name)(rn f name) i Zero (original_model _ _ md) pp (eq_reflexivity _ _) n0 nn) as eq.
 eapply ArithmeticFactTransport.transport;[|exact n0];eqs.
Qed.
Definition shifted G Q W R n D F U B ann name (M:derives G (conditions Q))(E:derives G (Eq F (lam ann (var name))))
 (T:derives G (ty Q n D F (pi U B)))(NF:derives G (norm Q n F))(P:derives G (ArithmeticCheckerFacts.model W R (Succ W)))(N:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [name;Zero])):derives G (raw Q Shift [Zero;U;B]).
Proof.
 assert (L:derives G (ty Q n D (lam ann (var name)) (pi U B))) by (eapply ArithmeticFactTransport.transport;[|exact T];eqs).
 assert (F0:derives G (norm Q n (lam ann (var name)))) by (eapply ArithmeticFactTransport.transport;[|exact NF];eqs).
 pose proof (and_left _ _ _ (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ n ann (var name) (normal_model _ _ M) F0)) as an.
 pose proof (and_right _ _ _ (ArithmeticTypedLambdaBody.body _ _ _ _ _ n D ann (var name) U B (normal_model _ _ M) an L)) as body.
 eapply ArithmeticSelectedVariableClassifier.variable_shift;[exact M|eapply numeric;[exact M|exact P|exact N|exact body]|exact body].
Qed.
Definition classifier G Q n U B V z (M:derives G (conditions Q))(S0:derives G (raw Q Shift [Zero;U;B]))(Norm:derives G (norm Q n U))
 (C:derives G (receipt Q n V B z)):derives G (Eq U z).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact C|];intros J f x h mv sub read;cbn [rename_formula].
 pose proof (mv _ M) as m;rewrite conditions_rename in m.
 pose proof (mv _ S0) as s;rewrite ArithmeticCheckerFacts.fact_rename in s.
 pose proof (ArithmeticShiftCancellation.cancel _ _ _ Zero (rn f V)(rn f U)(rn f B) x (original_model _ _ m) s sub) as eq.
 pose proof (mv _ Norm) as nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf.
 eapply (ArithmeticNormalReadIdentity.readback_identity J true);[exact (normal_model _ _ m)|exact nf|].
 eapply ArithmeticFactTransport.transport;[|exact read];eqs.
Qed.
Definition reenter G Q W R n D F V U B z ca cb g ann name u
 (M:derives G (conditions Q))(E:derives G (Eq F (lam ann (var name))))(P:derives G (ArithmeticCheckerFacts.model W R (Succ W)))(N:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [name;Zero]))(EU:derives G (Eq u V))(Grade:derives G (Eq cb g))
 (C:derives G (smaller Q n D F V U B z ca cb))(Sq:derives G (receipt Q n V B z)):derives G (endpt Q n D u z g).
Proof.
 pose proof (shifted G Q W R n D F U B ann name M E ltac:(near C) ltac:(near C) P N) as old.
 pose proof (classifier G Q n U B V z M old ltac:(near C) Sq) as ez.
 pose proof (symmetry _ _ _ EU) as vu.
 assert (sorts:derives G (Eq (srt cb)(srt g))) by (unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact Grade]).
 apply and_intro;[|apply and_intro;[|apply and_intro;[|near C]]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ C)))];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ C)))];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ C)))))];eqs.
Qed.
Theorem captured G Q W R v p q t n D u F V k y f a A name r U B z ca cb g
 (M:derives G (conditions Q))(P:derives G (ArithmeticCheckerFacts.model W R (Succ W)))(N:derives G (ArithmeticCheckerFacts.fact R (Succ W) Natural [name;Zero]))
 (MP:derives G (frm p))(MQ:derives G (frm (sh v q)))(MT:derives G (frm t))(E:derives G (Eq f (lam A (var name))))
 (H:derives G (capture p (sh v q) t n r u F V k y f a))(Grade:derives G (Eq cb g))
 (C:derives G (smaller Q n D F V U B z ca cb))(Sq:derives G (receipt Q n V B z)):derives G (endpt Q n D u z g).
Proof.
 pose proof (ArithmeticCapturedArgumentEndpoint.endpoint G p (sh v q) t W R n r u F V k y f a A name MP MT P N E H) as uv.
 eapply (ArithmeticCapturedVariableHistory.terminal G v q n f F k A name);[exact MQ|exact E|eapply and_left;do 3 eapply and_right;exact H|].
 intros J h ann mv eq;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof (mv _ M) as md;rewrite conditions_rename in md;pose proof (mv _ P) as pd;rewrite ArithmeticCheckerFacts.model_rename in pd.
 pose proof (mv _ N) as nn;rewrite ArithmeticCheckerFacts.fact_rename in nn;pose proof (mv _ Sq) as sq;rewrite ArithmeticNeutralClassifierReadback.receipt_ren in sq.
 pose proof (mv _ C) as ch;unfold smaller in ch;cbn [rename_formula] in ch;rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in ch.
 eapply (reenter J (rename_parameters h Q) (rn h W)(rn h R)(rn h n)(rn h D)(rn h F)(rn h V)(rn h U)(rn h B)(rn h z)(rn h ca)(rn h cb)(rn h g) ann (rn h name)(rn h u));
 [exact md|exact eq|exact pd|exact nn|exact (mv _ uv)|exact (mv _ Grade)|exact ch|exact sq].
Qed.
End ArithmeticCapturedIdentityTyping.
Print Assumptions ArithmeticCapturedIdentityTyping.captured.
