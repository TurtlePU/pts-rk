(** Keep the erasure of the old annotation and compute the erasure of the
    changed one by the actual original Substitute row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require TypedContext DomainRow.
From ManuscriptCompactContext Require Support.
From ManuscriptCompactGuards Require Guards.
From ManuscriptDeletionWalk Require FamilyCut.
From ManuscriptDeletionSeed Require SeedTyping.
From ManuscriptFixedSubstitute Require Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation md W R:=(model W R(Succ W)).
Local Abbreviation joint V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation has:=FamilyCut.has.
Local Abbreviation ext:=TypingProgram.extend.
Lemma original G V H W R n D E A j c s B g (six:derives G(joint V H W R))
 (body:derives G(typed V H(Succ n)(ext D A)(ext E j)c s B g)):derives G(has V H n A).
Proof.
 pose(wf:=TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ six body).
 eapply(DomainRow.with_erasure _ _ _ _ _ _ _ _ _ _ _ six wf);intros J f m y code.
 rewrite FamilyCut.has_ren;exact(FamilyCut.put _ _ _ _ _ y code).
Qed.
Lemma scope G V H W R U P z n A (raw:derives G(md W R))(six:derives G(joint V H W R))
 (dst:derives G(md U P))(fit:le G(it 320 z)U)(d:le G n z)(s:le G A z)(er:derives G(has V H n A)):
 derives G(fact P(Succ U)Scope[n;A]).
Proof.
 eapply(FamilyCut.read _ _ _ _ _ _ er);intros J f m y code;rewrite fact_rename.
 pose proof(m _ raw)as r;pose proof(m _ six)as h;pose proof(m _ dst)as p;rewrite model_rename in r,p;rewrite model_ren in h.
 pose proof(m _ fit)as size;cbn [rename_formula]in size;rewrite ArithmeticTermTowerBounds.iterate_rename in size.
 exact(Support.scope _ _ _ _ _ _ _ _ _ _ _ r h p size(m _ d)(m _ s)code).
Qed.
Lemma subject G W R V H n D E c s T g z
 (raw:derives G(md W R))(six:derives G(joint V H W R))(old:derives G(typed V H n D E c s T g))
 (wr:le G(it 290 z)W)(vr:le G(it 290 z)V)(dn:le G n z)(sb:le G s z):derives G(has V H n s).
Proof.
 eapply(SeedTyping.from_typing _ _ _ _ _ _ _ _ _ _ _ _ _ raw six old).
 intros J f m P L y orig joint0 _ code;rewrite FamilyCut.has_ren.
 pose proof(m _ raw)as r;rewrite model_rename in r;pose proof(m _ six)as h;rewrite model_ren in h.
 pose proof(m _ wr)as w;pose proof(m _ vr)as v;cbn [rename_formula]in w,v;rewrite ArithmeticTermTowerBounds.iterate_rename in w,v.
 apply(FamilyCut.put _ _ _ _ _ y);exact(Guards.code _ _ _ _ _ _ _ _ _ _ _ _ _ orig joint0 r h w v(m _ dn)(m _ sb)code).
Qed.
Lemma from_rows G W R V H n k u t x b a z (raw:derives G(md W R))(six:derives G(joint V H W R))
 (kn:le G k n)(op:derives G(erases V H n u b))(body:derives G(erases V H(Succ n)t a))
 (cut:derives G(fact R(Succ W)Substitute[k;u;t;x]))
 (wr:le G(it 290 z)W)(vr:le G(it 290 z)V)(dn:le G n z)(xs:le G x z):derives G(has V H n x).
Proof.
 eapply(Endpoint.construct G(Add V W)V H W R n k u b t a x _
  (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)raw six kn op body cut).
 intros J f P L y m orig joint0 _ _ code;rewrite FamilyCut.has_ren.
 pose proof(m _ raw)as r;rewrite model_rename in r;pose proof(m _ six)as h;rewrite model_ren in h.
 pose proof(m _ wr)as w;pose proof(m _ vr)as v;cbn [rename_formula]in w,v;rewrite ArithmeticTermTowerBounds.iterate_rename in w,v.
 apply(FamilyCut.put _ _ _ _ _ y);exact(Guards.code _ _ _ _ _ _ _ _ _ _ _ _ _ orig joint0 r h w v(m _ dn)(m _ xs)code).
Qed.
Lemma apply_body G W R V H n k u t x b z(raw:derives G(md W R))(six:derives G(joint V H W R))
 (kn:le G k n)(op:derives G(erases V H n u b))(body:derives G(has V H(Succ n)t))
 (cut:derives G(fact R(Succ W)Substitute[k;u;t;x]))
 (wr:le G(it 290 z)W)(vr:le G(it 290 z)V)(dn:le G n z)(xs:le G x z):derives G(has V H n x).
Proof.
 eapply(FamilyCut.read _ _ _ _ _ _ body);intros J f m a code;rewrite FamilyCut.has_ren.
 pose proof(m _ raw)as r;rewrite model_rename in r;pose proof(m _ six)as h;rewrite model_ren in h.
 pose proof(m _ op)as o;rewrite erases_ren in o;pose proof(m _ cut)as c0;rewrite fact_rename in c0.
 pose proof(m _ wr)as w;pose proof(m _ vr)as v;cbn [rename_formula]in w,v;rewrite ArithmeticTermTowerBounds.iterate_rename in w,v.
 exact(from_rows _ _ _ _ _ _ _ _ _ _ _ _ _ r h(m _ kn)o code c0 w v(m _ dn)(m _ xs)).
Qed.
Theorem change G W R V H n k u t x z(raw:derives G(md W R))(six:derives G(joint V H W R))
 (kn:le G k n)(op:derives G(has V H n u))(body:derives G(has V H(Succ n)t))
 (cut:derives G(fact R(Succ W)Substitute[k;u;t;x]))
 (wr:le G(it 290 z)W)(vr:le G(it 290 z)V)(dn:le G n z)(xs:le G x z):derives G(has V H n x).
Proof.
 eapply(FamilyCut.read _ _ _ _ _ _ op);intros J f m b code;rewrite FamilyCut.has_ren.
 pose proof(m _ raw)as r;rewrite model_rename in r;pose proof(m _ six)as h;rewrite model_ren in h.
 pose proof(m _ body)as o;rewrite FamilyCut.has_ren in o;pose proof(m _ cut)as c0;rewrite fact_rename in c0.
 pose proof(m _ wr)as w;pose proof(m _ vr)as v;cbn [rename_formula]in w,v;rewrite ArithmeticTermTowerBounds.iterate_rename in w,v.
 exact(apply_body _ _ _ _ _ _ _ _ _ _ _ _ r h(m _ kn)code o c0 w v(m _ dn)(m _ xs)).
Qed.
Print Assumptions change.
Print Assumptions subject.
