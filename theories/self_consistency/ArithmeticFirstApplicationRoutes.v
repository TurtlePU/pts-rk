(** Install the original application and its two operands in the funded
    occurrence graph at the actual first contractum. The fixed sweep uses the
    same lifted graph and has its own proved inclusion into the copy observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticApplicationOccurrenceRoutes ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampPrefixSupply ArithmeticSelectedDeclarationHead ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticOriginalApplicationBody ArithmeticOriginalApplicationOccurrences ArithmeticInitialApplicationCopy ArithmeticApplicationOccurrenceReturn ArithmeticOccurrenceApplicationImages ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteBudget ArithmeticSharedOccurrenceRoutes ArithmeticTypedContractumStamps ArithmeticTypedUniformContractum ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFirstApplicationRoutes.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation box:=ArithmeticOccurrenceCopyCarrier.fields.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation first:=ArithmeticInitialApplicationCopy.first.
Local Abbreviation avail:=ArithmeticSharedOccurrenceRoutes.available.
Local Abbreviation site:=ArithmeticApplicationOccurrenceReturn.at_site.
Local Abbreviation copybox:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let q:=constr:(and_right _ _ _ A) in get q].
Definition original (s:fs) V C:=box (s 12)(s 13) V C.
Definition word z (s:fs) l:=append (width z) Zero Zero Zero (s 5) l.
Definition received X p s f x r l h V C a v t q z H U P y b u c:=And (first X p s f x r l h V C a v)
 (And (Eq (s 10)(app y u))(And (Eq a (mark (r 5)b c))(And (avail (original s V C) t q z (carrier(obs X)) H U P)
 (site X q z (Succ Zero)(word z s l)(Succ(s 0))(extend (s 1)(s 2)) f x (s 7) r (s 0) y b u c)))).
Definition result G X p s f x t H U P Z:=forall K g r l h V C a v q z y b u c,ext G K g->derives K (received (ren g X)(rs g p)(rs g s)(rn g f)(rn g x) r l h V C a v (rs g t) q z (rn g H)(rn g U)(rn g P) y b u c)->derives K (rename_formula g Z).
Lemma first_ren X p s f x r l h V C a v g:rename_formula g (first X p s f x r l h V C a v)=first (ren g X)(rs g p)(rs g s)(rn g f)(rn g x)(rs g r)(rn g l)(rn g h)(rn g V)(rn g C)(rn g a)(rn g v).
Proof. unfold first;cbn [rename_formula];rewrite ArithmeticInitialApplicationCopy.source_ren,ArithmeticOccurrenceCopyDescent.models_ren,ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticUniformStampObservers.row_ren,ArithmeticInitialApplicationCopy.mark_ren;reflexivity. Qed.
Definition lift G X p s f x t H U P Z K g (m:ext G K g)(go:result G X p s f x t H U P Z):result K (ren g X)(rs g p)(rs g s)(rn g f)(rn g x)(rs g t)(rn g H)(rn g U)(rn g P)(rename_formula g Z).
Proof.
 intros J a r l h V C o v q z y b u c mv O;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go J _ r l h V C o v q z y b u c (ArithmeticRankedOccurrenceInduction.compose G K J g a m mv)).
 unfold received,first,ArithmeticInitialApplicationCopy.source,ArithmeticOriginalApplicationBody.data,ArithmeticOriginalApplicationBody.labelled,avail,ArithmeticOccurrenceCopyCarrier.includes,models,original,word,site,ArithmeticApplicationOccurrenceReturn.source,ArithmeticApplicationOccurrenceRoutes.paired in O|-*.
 rewrite (ArithmeticUniformSweepActions.row_ext (rs a(rs g p))(rs (fun i=>a(g i)) p)) in O by (intro;apply rename_term_comp).
 unfold rs in O|-*;cbn beta in O|-*;rewrite ren_comp,!rename_term_comp in O;exact O.
Defined.
Definition install G X p s f x r l h V C a v t q z H U P y b u c
 (I:derives G (first X p s f x r l h V C a v))(F:derives G (avail (original s V C) t q z (carrier(obs X)) H U P))
 (T:derives G (Le (Succ Zero) H))(E:derives G (Eq (s 10)(app y u)))(L:derives G (Eq a (mark (r 5)b c))):derives G (received X p s f x r l h V C a v t q z H U P y b u c).
Proof.
 pose proof (and_left _ _ _ I) as S;pose proof (and_left _ _ _ (and_right _ _ _ S)) as A.
 pose proof (ArithmeticOccurrenceApplicationImages.transport G (original s V C) Zero (s 5) l (s 6) (mark (r 5)(r 10)(r 12)) (s 10) a _ _ _ A E L (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ I)))) as pp.
 apply and_intro;[exact I|apply and_intro;[exact E|apply and_intro;[exact L|apply and_intro;[exact F|]]]].
 eapply (ArithmeticApplicationOccurrenceReturn.copied _ _ _ _ H Zero Zero _ _ _ _ _ _ _ _ _ _ _ Zero (s 5) l).
 - get F.
 - exact T.
 - pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))) as incl;eapply and_left;eapply and_right;exact incl.
 - eapply ArithmeticApplicationOccurrenceReturn.first;[get F|get F|eapply and_left;exact S].
 - eapply ArithmeticOccurrenceCopyCarrier.transfer;[get F|exact pp].
Defined.
Definition allocate G X p s f x r l h V C a v t H U P y b u c Z (I:derives G (first X p s f x r l h V C a v))(M:derives G (models t))(T:derives G (Le (Succ Zero) H))
 (E:derives G (Eq (s 10)(app y u)))(L:derives G (Eq a (mark (r 5)b c)))(go:result G X p s f x t H U P Z):derives G Z.
Proof.
 eapply (ArithmeticSharedOccurrenceRoutes.allocate G (original s V C) t (carrier(obs X)) H U P Z);[get I|exact M|].
 intros K g q z m F;eapply (go K g (rs g r)(rn g l)(rn g h)(rn g V)(rn g C)(rn g a)(rn g v) q z (rn g y)(rn g b)(rn g u)(rn g c) m).
 eapply install;[pose proof (m _ I) as i;rewrite first_ren in i;exact i|exact F|exact (m _ T)|pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite binary_rename in e;exact e|pose proof (m _ L) as e;cbn [rename_formula] in e;rewrite ArithmeticInitialApplicationCopy.mark_ren in e;exact e].
Defined.
Definition from_first G X p s f x r l h V C a v t H U P Z (I:derives G (first X p s f x r l h V C a v))(M:derives G (models t))(T:derives G (Le (Succ Zero) H))(go:result G X p s f x t H U P Z):derives G Z.
Proof.
 pose proof (and_left _ _ _ I) as S;pose proof (and_left _ _ _ (and_right _ _ _ S)) as A.
 pose proof (ArithmeticOccurrenceApplicationImages.transport G (original s V C) Zero (s 5) l (s 6)(mark (r 5)(r 10)(r 12))(s 10) a _ _ _ A (eq_reflexivity G _)(eq_reflexivity G _)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ I)))) as copied.
 eapply (ArithmeticOccurrenceApplicationImages.shapes G (original s V C) Zero (s 5) l f x (r 10)(r 12)(r 5)(s 10) a Z);[get I|exact copied|].
 intros K g y u b c m E L;eapply (allocate K (ren g X)(rs g p)(rs g s)(rn g f)(rn g x)(rs g r)(rn g l)(rn g h)(rn g V)(rn g C)(rn g a)(rn g v)(rs g t)(rn g H)(rn g U)(rn g P) y b u c).
 - pose proof (m _ I) as i;rewrite first_ren in i;exact i.
 - pose proof (m _ M) as e;rewrite ArithmeticOccurrenceCopyDescent.models_ren in e;exact e.
 - exact (m _ T).
 - exact E.
 - exact L.
 - exact (lift G X p s f x t H U P Z K g m go).
Defined.
Theorem from_window G X S1 p s f x t H U P Z (R:derives G (ArithmeticSelectedStampLeaves.ready X))(J:derives G (ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)))(SP:derives G (ArithmeticSelectedStampPrefixSupply.space (prefixes X)(obs X)))(D:derives G (ArithmeticTypedContractumStamps.window (obs X) s))(W:derives G (ArithmeticTypedUniformContractum.target (obs X) p s))(E:derives G (Eq (s 6)(app f x)))(M:derives G (models t))(T:derives G (Le (Succ Zero) H))(go:result G X p s f x t H U P Z):derives G Z.
Proof.
 eapply (ArithmeticInitialApplicationCopy.from_window G X S1 p s f x Z R J SP D W E);intros K g r l h V C a v m I.
 eapply (from_first K (ren g X)(rs g p)(rs g s)(rn g f)(rn g x) r l h V C a v (rs g t)(rn g H)(rn g U)(rn g P));[exact I|pose proof (m _ M) as e;rewrite ArithmeticOccurrenceCopyDescent.models_ren in e;exact e|exact (m _ T)|exact (lift G X p s f x t H U P Z K g m go)].
Qed.
End ArithmeticFirstApplicationRoutes.
Print Assumptions ArithmeticFirstApplicationRoutes.from_window.
