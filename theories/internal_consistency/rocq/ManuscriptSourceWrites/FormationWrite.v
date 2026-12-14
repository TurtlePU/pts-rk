(** Reuse a six-rule certificate at an independently selected formation of
    the same original classifier. Both lookups use the same source tagger. *)
From Stdlib Require Import List Lia.
From ManuscriptComparisonCases Require FormationAgreement PairLevel.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation pair:=CertificateLabels.paired.
Local Abbreviation formed e tags:=(Faithful.formed(e 0)(e 1)tags).
Lemma at_equal G L K V H n D E c s l A B g k
 (one:derives G(Eq A B))(two:derives G(Eq g k))(proof:derives G(pair L K V H n D E c s l A g)):
 derives G(pair L K V H n D E c s l B k).
Proof.
 apply and_intro;[|exact(and_right _ _ _ proof)]. eapply(ArithmeticCallArguments.facts_equal _ _ _ _ [n;D;E;c;s;A;g]);
 [reflexivity| |exact(and_left _ _ _ proof)]. intros [|[|[|[|[|[|[|i]]]]]]] _;cbn[nth];try apply eq_reflexivity;try assumption.
Qed.
Theorem at_formation G e tags h k z d C T a b p q x l y j g g' n L K V H D E c s labels
 (md:derives G(PairLevel.resources e tags))(span:derives G(Le(Conversion.index e(Add h k))(e 11)))
 (paid:derives G(Le z(e 12)))(digit:derives G(Conversion.target e(Add h k)z))
 (hp:derives G(Depth.tree(e 18)(e 19)p h))(hq:derives G(Depth.tree(e 18)(e 19)q k))
 (depth:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (first:derives G(formed e tags d C T a p x l g))(second:derives G(formed e tags d C T b q y j g'))
 (written:derives G(pair L K V H n D E c s labels x g)):
 derives G(pair L K V H n D E c s labels y g').
Proof.
 pose(left:=and_right _ _ _ first). pose(right:=and_right _ _ _ second).
 pose(F:=FormationAgreement.from_formations G e tags h k z p q d C T a b n x l y j g g' md span paid digit hp hq
  (and_left _ _ _ first)(and_left _ _ _ second)depth(and_left _ _ _(and_right _ _ _ left))(and_left _ _ _(and_right _ _ _ right))
  (and_left _ _ _ left)(and_left _ _ _ right)).
 exact(at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ F)(and_right _ _ _(and_right _ _ _ F))written).
Qed.
Print Assumptions at_formation.
