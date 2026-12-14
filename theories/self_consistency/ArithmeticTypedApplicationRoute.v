(** Classify a route from one actual original application typing. A lambda
    endpoint forces the contraction alternative: the old function reached a
    real lambda, the old argument reached the actual argument and the
    remaining action suffix begins at that precise substitution result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticApplicationOccurrenceRoutes ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticSharedApplicationReturn ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassStorage ArithmeticLiftedPassCases ArithmeticTypedRetainedRoute ArithmeticRetainedRouteSyntax ArithmeticApplicationRouteSplitSyntax ArithmeticApplicationRouteSplitSetup ArithmeticApplicationRouteSplitCopy ArithmeticApplicationRouteSplitSweep ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticTypedApplicationRoute.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticApplicationRouteSplitSyntax.ArithmeticApplicationRouteSplitSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation box:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation copybox:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation seed:=ArithmeticApplicationRouteSplitSetup.seed.
Local Abbreviation setup:=ArithmeticApplicationRouteSplitSetup.setup.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition rules:ArithmeticOccurrenceRouteInduction.laws target setup.
Proof. constructor;[intros G p M;apply ArithmeticApplicationRouteSplitSetup.start;exact M|intros G p d w n u a u' a' M F P O E;exact (ArithmeticApplicationRouteSplitSweep.sweep _ _ _ _ _ _ _ _ _ M F P O E)|intros G p d w n u a k x e u' a' M F _ O E;exact (ArithmeticApplicationRouteSplitCopy.copy _ _ _ _ _ _ _ _ _ _ _ _ M F O E)]. Defined.
Theorem classify G p d w n u a (M:derives G (seed p))(F:derives G (Le d (p 13)))(R:derives G (head p d w n u a)):derives G (output p d w n u a).
Proof. eapply (ArithmeticOccurrenceRouteInduction.run target setup rules);[pose proof (and_left _ _ _ M) as fm;get fm|exact M|exact F|exact R]. Qed.
Theorem generated G p d w n u a A t (M:derives G (seed p))(F:derives G (Le d (p 13)))(R:derives G (head p d w n u a))(E:derives G (Eq u (lam A t))):derives G (branch true p d w n u a).
Proof.
 eapply or_elim;[exact (classify _ _ _ _ _ _ _ M F R)| |apply here].
 eapply (open_branch _ false p d w n u a);[apply here|];intros K f s m bound V;pose proof (m _ (under _ _ _ E)) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq.
 apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|eapply transitivity;[apply symmetry;exact eq|eapply and_left;exact V]];discriminate.
Qed.
Definition state (p q:fs) z H n f x (r:fs) (i:nat):=match i with
 |8=>box p 2|9=>box p 3|10=>box p 4|11=>box p 5|12=>z|13=>H|14=>n|15=>app f x|16=>mark(r 5)(r 10)(r 12)|17=>f|18=>x|19=>r 10|20=>r 12|21=>r 5|_=>q i end.
Definition initialize G X p q o z H n D f x T r (S:derives G (shared p q o z (carrier(obs X)) H))(P:derives G (tables(box p)))(O:derives G (orig X n D f x T r)):derives G (seed (state p q z H n f x r)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ S))) as incl;pose proof (and_right _ _ _ (and_right _ _ _ O)) as labs.
 apply and_intro;[get S|apply and_intro;[eapply ArithmeticTypedRetainedRoute.replace_model;[apply symmetry;get S|apply symmetry;get S|exact P]|apply and_intro;[eapply and_left;eapply and_right;exact incl|apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|apply and_intro]]]]].
 - eapply (ArithmeticApplicationOccurrenceRoutes.fields _ X z n D f (r 9)(r 10)(r 11));[get S|get labs].
 - eapply (ArithmeticApplicationOccurrenceRoutes.fields _ X z n D x (r 3)(r 12)(r 13));[get S|get labs].
Defined.
Theorem at_lambda G X p q o z H n D f x T r d w m u a B v (S:derives G (shared p q o z (carrier(obs X)) H))(P:derives G (tables(box p)))(O:derives G (orig X n D f x T r))
 (F:derives G (Le d H))(R:derives G (live q z d w n (app f x)(mark(r 5)(r 10)(r 12)) m u a))(E:derives G (Eq u (lam B v))):derives G (branch true (state p q z H n f x r) d w m u a).
Proof. eapply (generated _ _ _ _ _ _ _ B v);[exact (initialize _ _ _ _ _ _ _ _ _ _ _ _ _ S P O)|exact F|do 3 eapply and_right;exact R|exact E]. Qed.
Definition replay_copy G X p q o z H n f x r s (M:derives G (shared p q o z (carrier(obs X)) H))(P:derives G (prefix (state p q z H n f x r) s)):derives G (moves (copybox q) Zero (s 8)(s 10)(s 11)(s 17)(s 12)(s 13)).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ P))) as D;eapply (ArithmeticOccurrenceCopyCarrier.transfer G (ArithmeticSharedApplicationReturn.observers p));[get M|apply and_intro;[do 3 eapply and_right;exact D|eapply and_left;do 2 eapply and_right;exact D]]. Defined.
End ArithmeticTypedApplicationRoute.
Print Assumptions ArithmeticTypedApplicationRoute.at_lambda.
Print Assumptions ArithmeticTypedApplicationRoute.replay_copy.
