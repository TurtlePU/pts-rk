(** Both ends of an application retain the same original typing rule and
    action word. A split recovers each specific source classifier, while a
    copy or a sweep produces two genuine successor routes in the same table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRankedRedexProgram ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedZeroHead ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticLiftedPassProgram ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticApplicationOccurrenceRoutes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation code:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation triple:=ArithmeticOccurrenceRouteLive.triple.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation copybox:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Definition swept (p:fs):=(ArithmeticLiftedPassProgram.fact (p 6)(p 7)).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in get v].
Definition occurrence X p z d w n D t T v l h m u a:=And (norm (obs X) n t)(And (typ (obs X) n D t T)(And (payload X n D t v l h)(live p z d w n t l m u a))).
Definition paired X p z d w n D f x T (s:fs) m y b v c:=And (origin X n D f x T s)
 (And (live p z d w n f (s 10) m y b)(live p z d w n x (s 12) m v c)).
Lemma paired_ren X p z d w n D f x T s m y b v c g:rename_formula g (paired X p z d w n D f x T s m y b v c)=paired (ren g X)(rs g p)(rn g z)(rn g d)(rn g w)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)(rs g s)(rn g m)(rn g y)(rn g b)(rn g v)(rn g c).
Proof. unfold paired;cbn [rename_formula];rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,!ArithmeticOccurrenceRouteLive.live_ren;reflexivity. Qed.
Definition fields G X z n D t v l h (B:derives G (Le (carrier (obs X)) z))(O:derives G (payload X n D t v l h)):derives G (triple z n t l).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ O))) as r.
 apply and_intro;[|apply and_intro];eapply transitive;[|exact B| |exact B| |exact B];first [exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 1 r)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 2 r)|exact (ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 r)].
Defined.
Definition begin G X p z H n D f x T s (M:derives G (funds p z H))(B:derives G (Le (carrier (obs X)) z))(O:derives G (origin X n D f x T s)):derives G (paired X p z Zero Zero n D f x T s n f (s 10) x (s 12)).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ O)) as mark;apply and_intro;[exact O|apply and_intro].
 - eapply ArithmeticOccurrenceRouteLive.start;[exact M|eapply (fields G X z n D f (s 9)(s 10)(s 11));[exact B|get mark]].
 - eapply ArithmeticOccurrenceRouteLive.start;[exact M|eapply (fields G X z n D x (s 3)(s 12)(s 13));[exact B|get mark]].
Defined.
Theorem descend G X p z d w n D f x T s m y b v c (M:derives G (ArithmeticSelectedStampLeaves.ready X))(O:derives G (paired X p z d w n D f x T s m y b v c)):
 derives G (And (occurrence X p z d w n D f (pi (s 0)(s 1))(s 9)(s 10)(s 11) m y b)(occurrence X p z d w n D x (s 0)(s 3)(s 12)(s 13) m v c)).
Proof. pose proof (and_left _ _ _ O) as src;pose proof (and_left _ _ _ src) as ty;pose proof (and_right _ _ _ (and_right _ _ _ src)) as mark;pose proof (and_left _ _ _ ty) as normal.
 apply and_intro;apply and_intro;first [exact (ArithmeticFusedZeroHead.first G (obs X) AppNode n f x (and_left _ _ _ M) normal)|exact (ArithmeticFusedZeroHead.second G (obs X) AppNode n f x (and_left _ _ _ M) normal)|apply and_intro;[get ty|apply and_intro;[get mark|get O]]].
Qed.
Theorem copy G X p z H d w n D f x T s m y b v c k a l yy bb vv cc j (M:derives G (funds p z H))(D0:derives G (Le (Succ d) H))(CM:derives G (ArithmeticOccurrenceCopyDescent.models (copybox p)))
 (O:derives G (paired X p z d w n D f x T s (Succ m) y b v c))(C:derives G (moves (copybox p) k a l (app y v)(code (s 5) b c)(app yy vv)(code j bb cc))):
 derives G (And (Eq (s 5) j)(paired X p z (Succ d)(append (width z) d w k a l) n D f x T s m yy bb vv cc)).
Proof. pose proof (ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CM C) as E;apply and_intro;[get E|apply and_intro;[get O|apply and_intro;eapply ArithmeticOccurrenceRouteLive.copy;[exact M|exact D0|get O|get E|exact M|exact D0|get O|get E]]]. Qed.
Theorem sweep G X p z H d w n D f x T s m y b v c yy bb vv cc (M:derives G (funds p z H))(D0:derives G (Le (Succ d) H))
 (O:derives G (paired X p z d w n D f x T s m y b v c))(L:derives G (swept p m y b yy bb))(R:derives G (swept p m v c vv cc)):
 derives G (paired X p z (Succ d) w n D f x T s m yy bb vv cc).
Proof. apply and_intro;[get O|apply and_intro;eapply ArithmeticOccurrenceRouteLive.sweep;[exact M|exact D0|get O|exact L|exact M|exact D0|get O|exact R]]. Qed.
End ArithmeticApplicationOccurrenceRoutes.
Print Assumptions ArithmeticApplicationOccurrenceRoutes.descend.
Print Assumptions ArithmeticApplicationOccurrenceRoutes.copy.
Print Assumptions ArithmeticApplicationOccurrenceRoutes.sweep.
