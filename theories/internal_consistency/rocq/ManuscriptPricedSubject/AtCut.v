(** Allocate all scratch tables privately, then return the selected parent
    edge to the supplied receiver. Both children and the full cut are read
    over one source raw model here. *)
From ManuscriptPricedSubject Require Result Compact Inspected Body Prefix.
From ManuscriptHitSubject Require Window Join.
From ManuscriptCompactGuards Require Guards.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites AnswerViews.
From ManuscriptUntaggedEquality Require StageAllocation.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation Q:=Double.ceiling. Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation ap:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation md W R:=(model W R(Succ W)). Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Ltac original m h:=let row:=fresh "orig" in pose proof(m _ h)as row;rewrite model_rename in row;exact row.
Ltac joint m h:=let row:=fresh "joint" in pose proof(m _ h)as row;rewrite model_ren in row;exact row.
Ltac capacity m h:=let p:=fresh in pose proof(m _ h)as p;cbn [rename_formula]in p;unfold Guards.width in p;
 rewrite ArithmeticTermTowerBounds.iterate_rename in p;exact p.
Ltac appl m h:=let p:=fresh in pose proof(m _ h)as p;cbn [rename_formula]in p;rewrite ArithmeticBinaryConstructors.binary_rename in p;exact p.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem run G z W R V H U P X K B n f u a b v x l r g ev ef eu d h
 (old:derives G(md W R))(ty:derives G(six V H W R))(dst:derives G(md U P))(recv:derives G(six X K U P))
 (w:le G W z)(s:le G V z)(D:le G d z)(H0:le G h z)
 (op:derives G(erases V H n f l))(arg:derives G(erases V H n u r))
 (fn:derives G(erases V H n(lam a b)g))(val':derives G(erases V H n v ev))
 (left:derives G(SignedRows.row V H n ef l g))(right:derives G(SignedRows.row V H n eu r ev))
 (cut:derives G(sub W R Zero v b x))(r0:le G r(Q d))(g0:le G g(Q d))(v0:le G ev(Q d))
 (ef0:le G ef(Q h))(eu0:le G eu(Q h))(wu:le G(Guards.width B)U)(wx:le G(Guards.width B)X)
 (dn:le G n B)(ds:le G(ap f u)B)(dt:le G x B)(db:le G(Prefix.output d h)B):
 derives G(Result.result X K n(ap f u)(ap l r)x(Prefix.output d h)).
Proof.
 eapply(StageAllocation.open_at G z 2112 3 Window.levels);intros J j m A L group.
 rewrite Result.result_ren,Body.output_ren,!ArithmeticBinaryConstructors.binary_rename.
 assert(frame:Window.frame J(rn j z)(rn j V)(rn j H)(rn j W)(rn j R)A L).
 { constructor;[exact(m _ s)|exact(m _ w)|original m old|joint m ty|exact group]. }
 eapply(Compact.copy J (Window.raw_width(rn j z))A(Window.width(rn j z))(L 2)(rn j U)(rn j P)(rn j X)(rn j K)(rn j B));
 [exact(Window.raw_model _ _ _ _ _ _ _ _ frame)|exact(Window.member _ _ _ _ _ _ _ _ frame 2 ltac:(lia))|
 original m dst|joint m recv|capacity m wu|capacity m wx|exact(m _ dn)|appl m ds|exact(m _ dt)|exact(m _ db)|].
 apply(Inspected.selected _ _ _ _ _ _ _ _ frame(rn j n)(rn j f)(rn j u)(rn j x)(rn j l)(rn j r)(rn j v)(rn j a)(rn j b)
  (rn j g)(rn j ev)(rn j ef)(rn j eu)(rn j d)(rn j h)(m _ D)(m _ H0));
 first[Join.carried m op|Join.carried m arg|Join.carried m fn|Join.carried m val'|Join.carried m left|Join.carried m right|
 Join.carried m cut|exact(m _ r0)|exact(m _ g0)|exact(m _ v0)|exact(m _ ef0)|exact(m _ eu0)].
Qed.
Print Assumptions run.
