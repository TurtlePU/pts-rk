(** Apply the measured weakening at the parent digit with its actual local ticket. *)
From SourceInduction Require Import Assembler.
From ManuscriptFormationHeight Require Depth.
From ManuscriptStandaloneWeak Require Endpoint Input Site.
From ManuscriptWeakPrice Require Price Physical.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition focus W V a out:=And(Endpoint.result W V a)
 (And(Le(Price.scoped W V(Site.height a))out)(Le(Price.side W)out)).
Lemma heights:(Price.receipt_levels,Price.scope_levels,Price.shift_levels)=(3337,3364,519).
Proof. reflexivity. Qed.
Lemma supported:Price.scope_levels<=4070.
Proof. vm_compute;lia. Qed.
Theorem from_widths G W R V H a out q
 (source:Input.source G W R V H a)(raw:derives G(model W R(Succ W)))(measures:derives G(Depth.model V H))
 (w:derives G(Le W q))(depth_width:derives G(Le V q))(scheduled:derives G(Le(it Price.scope_levels q)out)):
 derives G(focus W V a out).
Proof.
 apply and_intro;[exact(Endpoint.from_typing G W R V H a raw measures source)|].
 apply and_intro;[exact(transitive _ _ _ _ (Price.from_source _ _ _ _ _ _ _ source w depth_width)scheduled)|].
 eapply transitive;[exact(Price.shift_fits _ _ _ w)|];eapply transitive;[|exact scheduled].
 exact(ArithmeticTermTowerBounds.height_monotone Price.shift_levels Price.scope_levels ltac:(vm_compute;lia) G q).
Qed.
Theorem from_ticket G n P W R V H a out cs js q R0
 (source:Input.source G W R V H a)(raw:derives G(model W R(Succ W)))(measures:derives G(Depth.model V H))
 (depth_width:derives G(Le V q))(paid:derives G(ticket n Price.scope_levels P W R0 out cs js q)):
 derives G(focus W V a out).
Proof.
 exact(from_widths _ _ _ _ _ _ _ _ source raw measures (and_left _ _ _ paid)depth_width
    (and_left _ _ _(and_right _ _ _ paid))).
Qed.
Definition dispatch:=Physical.dispatch Price.scope_levels supported.
Theorem exact_three G h M b T i x y V c (seg:derives G(ArithmeticTowerSyntax.segment h M b T))
 (inside:derives G(Le(ArithmeticTowerFixedIteration.advance 2442 i)h))
 (old:derives G(ArithmeticBoundedDigits.digitF T b i x))
 (new:derives G(ArithmeticBoundedDigits.digitF T b(ArithmeticTowerFixedIteration.advance 2442 i)y)):
 derives G(Le(Succ y)(Price.receipt x V c)).
Proof.
 eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticEquality.successor;
   exact(ArithmeticTowerFixedIteration.repeated 2442 G h M b T i y x seg inside new old)|].
 apply Price.exceeds_three.
Qed.
Print Assumptions from_widths.
Print Assumptions from_ticket.
Print Assumptions dispatch.
Print Assumptions exact_three.
