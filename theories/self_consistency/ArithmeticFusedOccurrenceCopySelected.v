(** At a physically returned original variable call, recover the source
    lambda from the first substitution. Its declared body and the worker's
    literal term/stamp copy start a new occurrence history in the funded
    tables, even when the generated argument has redexes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticRankStampWitness ArithmeticLambdaGradeDecoration ArithmeticTypedEnvironmentSyntax ArithmeticFirstCalleeIdentity
 ArithmeticFirstCalleeGrades ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRoutes
 ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticSharedApplicationReturn ArithmeticApplicationOccurrenceRoutes
 ArithmeticFirstApplicationRoutes ArithmeticFirstApplicationReturn ArithmeticApplicationOccurrenceReturn ArithmeticLiftedPassStorage
 ArithmeticLiftedPassConstructors ArithmeticUniformLambdaView ArithmeticUniformSweepBetaSource ArithmeticTypedRetainedRoute
 ArithmeticLambdaCallOrigin ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopySelected.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar).
Local Abbreviation env:=(binary GExtend). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live. Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier. Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared.
Local Abbreviation init:=ArithmeticFirstApplicationRoutes.original. Local Abbreviation argword:=ArithmeticFirstApplicationRoutes.word.
Local Abbreviation src:=ArithmeticFirstApplicationRoutes.received. Local Abbreviation returned:=ArithmeticApplicationOccurrenceReturn.returned.
Local Abbreviation observers:=ArithmeticSharedApplicationReturn.observers. Local Abbreviation tbl:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation passes:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation marked:=ArithmeticLambdaGradeDecoration.marked. Local Abbreviation typed:=ArithmeticLambdaGradeDecoration.typed.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation typing:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].

Definition body X q z n D A t C j tag flag (s r:fs) label:=
 And (Eq (s 1)n) (And (typing (obs X)(Succ n)(env D A)t C)
 (And (payload X (Succ n)(env D A)t j tag flag)
 (And (move (box q) Zero (r 6)(r 7)t tag (r 9) label)
 (live q z (Succ Zero)(append (width z) Zero Zero Zero (r 6)(r 7))(Succ n)t tag (s 1)(r 9) label)))).

Theorem at_return G X p q work z H (w o:fs) c arg h V C a v y b u j steps s r label
 ann t cv i res l lh tag flag old d P cod sc ac bc
 (first:derives G (src X work w (var c) arg o (bind cv i l tag) h V C a v (observers p) q z H (tbl p 0)(tbl p 1) y b u j))
 (okay:derives G (passes(tbl p)))(M:derives G (ready X))(time:derives G (Le (Succ steps) H))
 (hit:derives G (returned X q z steps (argword z w (bind cv i l tag))(Succ(w 0))(env(w 1)(w 2))(var c) arg (w 7) o s r label))
 (original:derives G (Eq(w 5)(lam ann t)))(source:derives G (typed X (w 0)(w 1)ann t cod sc cv ac i bc res))
 (mark:derives G (marked X (w 0)(w 1)ann t cv i res l lh tag flag))(F:frame G p old s d r P):
 derives G (And (Eq i (r 14))(And (Eq res (r 13))(body X q z (w 0)(w 1) ann t cod res tag flag s r label))).
Proof.
 pose (known:=ArithmeticFirstCalleeIdentity.at_return G X p q work z H w o c arg (bind cv i l tag) h V C a v y b u j steps s r label first okay M time hit).
 pose (raw:=transitivity _ _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ known))) original).
 pose (labels:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ known))).
 pose (depth:=and_left _ _ _ (and_right _ _ _ known)).
 pose (part:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F).
 pose (agreement:=ArithmeticFirstCalleeGrades.literal G X p (w 0)(w 1)ann t cv i res l lh tag flag
 d (s 1)(r 2)(r 3)(r 4)(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16) M
 (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F) mark part raw labels).
 pose (split:=ArithmeticPairDeductions.second _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ part)) labels)).
 pose (tag_eq:=ArithmeticPairDeductions.second _ _ _ _ _ split).
 pose (raw_eq:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
 assert (cp:derives G (move (box q) Zero (r 6)(r 7)t tag (r 9)label)).
 { pose (step:=and_right _ _ _ (and_right _ _ _ hit));apply and_intro;
   [eapply ArithmeticFactTransport.transport;[|eapply and_left;exact step]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact step]];
   repeat first [split|exact tt|apply eq_reflexivity|exact raw_eq|exact tag_eq]. }
 assert (money:derives G (shared p q (init w V C) z (carrier(obs X)) H)) by field first.
 pose (bodyrow:=and_right _ _ _ (and_right _ _ _ mark)).
 pose (bounds:=ArithmeticApplicationOccurrenceRoutes.fields _ X z (Succ(w 0))(env(w 1)ann)t res tag flag ltac:(field money) bodyrow).
 pose (start:=ArithmeticOccurrenceRouteLive.start _ _ _ _ _ _ _ (and_left _ _ _ money) bounds).
 apply and_intro;[field agreement|apply and_intro;[field agreement|]].
 unfold body;apply and_intro;[exact depth|];apply and_intro;[pose (parts:=and_right _ _ _ (and_right _ _ _ source));field parts|apply and_intro;[exact bodyrow|apply and_intro;[exact cp|]]].
 eapply ArithmeticOccurrenceRouteLive.copy;[field money| | |exact cp].
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact time].
 - eapply (ArithmeticFirstApplicationReturn.current _ _ _ _ _ _ _ _ (Succ(w 0)) t tag);[apply ArithmeticEquality.successor,symmetry;exact depth|apply eq_reflexivity|apply eq_reflexivity|exact start].
Qed.
End ArithmeticFusedOccurrenceCopySelected.
Print Assumptions ArithmeticFusedOccurrenceCopySelected.at_return.
