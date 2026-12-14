(** The guarded whole writer for an original product. Both calls descend
    to physical keys and the family call uses the actual domain full tag. *)
From Stdlib Require Import List.
From ManuscriptFinalBinder Require Write Product Display Under.
From ManuscriptFinalChildStrong Require Read Ports Carry.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Schema Walk Request.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptSourceSix Require SignedGraft.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation op:=SubjectTags.product_case.
Local Abbreviation ext:=(binary GExtend).

Section Node.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b)(guard:Main.guard G e v).
Local Ltac carry m J f req1 seen safe :=
 pose proof(m _ asked)as req1;rewrite Schema.inputs_ren in req1;
 pose(seen:=Carry.site _ _ _ _ _ _ _ _ _ m site);
 pose(safe:=Main.move _ _ _ _ _ m guard).
Theorem right x q T g
 (bounds:derives G(Le x(it 32(it 128(t e 0)))))
 (left:derives G(fact(v 18)(Succ(v 17)) Code[a 2;b 9;x]))
 (family:derives G(GradeInduction.typed(v 17)(v 18)(Succ(a 2))(ext(v 7)(b 9))(ext(v 8)(a 8))q(b 11)T g)):
 derives G(Request.result v).
Proof.
 eapply(Product.pick world asked site guard true _ _ _ _ _ _ family).
 intros J f m y size code;rewrite Schema.result_ren.
 carry m J f next seen safe. pose(env:=Schema.move _ _ _ _ m world).
 pose proof(m _ bounds)as bx;cbn[rename_formula]in bx;rewrite !ArithmeticTermTowerBounds.iterate_rename in bx.
 rewrite ArithmeticTermTowerBounds.iterate_rename in size.
 pose proof(m _ left)as dom;rewrite fact_rename in dom.
 exact(Product.charge env next seen safe (rn f x)y dom code bx size(Display.product _ _ _ _ _ _ env next seen)).
Qed.
End Node.
Section Node.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b)(guard:Main.guard G e v).
Local Ltac carry m J f req1 seen safe :=
 pose proof(m _ asked)as req1;rewrite Schema.inputs_ren in req1;
 pose(seen:=Carry.site _ _ _ _ _ _ _ _ _ m site);
 pose(safe:=Main.move _ _ _ _ _ m guard).
Theorem both p A i q B j
 (domain:derives G(GradeInduction.typed(v 17)(v 18)(a 2)(v 7)(v 8)p(b 9)A i))
 (family:derives G(GradeInduction.typed(v 17)(v 18)(Succ(a 2))(ext(v 7)(b 9))(ext(v 8)(a 8))q(b 11)B j)):
 derives G(Request.result v).
Proof.
 eapply(Product.pick world asked site guard false _ _ _ _ _ _ domain).
 intros J f m x size code;rewrite Schema.result_ren.
 carry m J f next seen safe.
 pose proof(m _ family)as body;unfold GradeInduction.typed in body;rewrite fact_rename in body.
 cbn[map rename_term]in body;rewrite !ArithmeticBinaryConstructors.binary_rename in body.
 rewrite ArithmeticTermTowerBounds.iterate_rename in size.
 exact(right (G:=J)(e:=act f e)(c:=rn f c)(v:=act f v)(a:=act f a)(b:=act f b)
  (Schema.move _ _ _ _ m world) next seen safe x (rn f q)(rn f B)(rn f j) size code body).
Qed.
End Node.

Theorem write : Main.writer op.
Proof.
 intros G e c v a b world asked site guard calls.
 eapply(Ports.product_domain G e c v a b _ world asked site guard calls).
 intros J f m z u q stage high formation paid pair;rewrite Schema.result_ren.
 pose(env:=Schema.move _ _ _ _ m world). pose proof(m _ asked)as next;rewrite Schema.inputs_ren in next.
 pose(seen:=Carry.site _ _ _ _ _ _ _ _ _ m site). pose(safe:=Main.move _ _ _ _ _ m guard).
 pose(service:=Carry.children _ _ _ _ _ _ _ m calls).
 pose(ty:=and_left _ _ _ pair).
 pose(domain:=Under.aligned _ _ _ _ true _ _ q(u 2)(u 4)env next seen ty).
 eapply(Under.product env next safe seen service q(u 2)(u 4)_ ty).
 intros I g move z' u' q' dg hi sel price rhs;rewrite Schema.result_ren.
 pose(env':=Schema.move _ _ _ _ move env). pose proof(move _ next)as last;rewrite Schema.inputs_ren in last.
 pose(seen':=Carry.site _ _ _ _ _ _ _ _ _ move seen).
 pose(safe':=Main.move _ _ _ _ _ move safe).
 pose proof(move _ domain)as fn;unfold GradeInduction.typed in fn;rewrite fact_rename in fn.
 exact(both env' last seen' safe' (rn g q)(rn g(u 2))(rn g(u 4))q'(u' 2)(u' 4)fn(and_left _ _ _ rhs)).
Qed.
Print Assumptions write.
