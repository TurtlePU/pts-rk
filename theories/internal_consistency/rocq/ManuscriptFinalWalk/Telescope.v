(** Price both transformed contexts by the depth of the original judgment.
    Every binder contributes one application of the source tagger's existing
    binary-constructor estimate. The two codes can be used at every child. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticDecoration Require Storage TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticPairEnvelope
 ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticCallSyntax ArithmeticFiniteSetActions ArithmeticCallEnvelope ArithmeticTreeCodes.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition account W n D E:=And(Storage.paid(Add W n)D)(Storage.paid(Add W n)E).
Lemma sub W n D E s:subst_formula s(account W n D E)=account(subst_term s W)(subst_term s n)(subst_term s D)(subst_term s E).
Proof. unfold account,Storage.paid,Storage.exponent,ArithmeticPairEnvelope.envelope;cbn [subst_formula subst_term];
 rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma moved W n D E f:rename_formula f(account W n D E)=account(rn f W)(rn f n)(rn f D)(rn f E).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma start G W (empty:le G HeadFacts.empty W):derives G(account W Zero HeadFacts.empty HeadFacts.empty).
Proof. apply and_intro;apply Storage.raw;exact(transitive _ _ _ _ empty(ArithmeticAdditionCancellation.extend_right G W Zero)). Qed.
Definition ceiling W:=Exp(Storage.exponent(Add W W)).
Lemma funds G W n D E (p:derives G(account W n D E))(h:le G n W):
 (le G D(ceiling W)*le G E(ceiling W))%type.
Proof.
 pose(upper:=ArithmeticAdditionOrder.right_monotone _ _ _ W h).
 split;match goal with |-derives _ (Le ?s _) =>
   eapply transitive;[apply (ArithmeticAdditionCancellation.extend_right G s(numeral 16))|];
   apply (Storage.grow G (Add W n)(Add W W)s upper);
   first[exact(and_left _ _ _ p)|exact(and_right _ _ _ p)]end.
Qed.
Lemma ceiling_bound G W:le G(ceiling W)(it 128 W).
Proof.
 change(ceiling W)with(subst_term(fun _=>W)(ceiling(Var 0))).
 eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros;apply reflexive|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma cell G z D A (tag:derives G(Storage.paid z (atom GExtend)))(d:derives G(Storage.paid z D))(a:derives G(Storage.paid z A)):
 derives G(Storage.paid(Succ z)(TypingProgram.extend D A)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply Storage.advance|]. apply ArithmeticPairEnvelope.pair_envelope.
 - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticCallEnvelope.next_increases|exact tag].
 - exact(ArithmeticPairEnvelope.pair_envelope _ _ _ _ d a). Qed.
Theorem extend G W n D E p A g (old:derives G(account W n D E))
 (tag:le G(atom GExtend)W)(within:le G p W)(domain:derives G(Storage.paid p A))(rank:le G g W):
 derives G(account W(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E g)).
Proof.
 pose(base:=ArithmeticAdditionCancellation.extend_right G W n).
 pose(a:=Storage.grow _ _ _ _ (transitive _ _ _ _ within base)domain).
 pose(v:=Storage.raw _ _ _ (transitive _ _ _ _ rank base)).
 pose(D':=cell G(Add W n) D A (Storage.raw _ _ _ (transitive _ _ _ _ tag base))(and_left _ _ _ old)a).
 pose(E':=cell G(Add W n) E g (Storage.raw _ _ _ (transitive _ _ _ _ tag base))(and_right _ _ _ old)v).
 assert(next:le G(Succ(Add W n))(Add W(Succ n))).
 { eapply right_equality;[apply ArithmeticEquality.symmetry,arithmetic,addition_successor|apply reflexive]. }
 exact(and_intro _ _ _ (Storage.grow _ _ _ _ next D')(Storage.grow _ _ _ _ next E')).
Qed.
Print Assumptions extend.
Print Assumptions funds.
