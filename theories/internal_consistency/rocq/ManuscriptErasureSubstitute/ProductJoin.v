(** Install the actual product clause with its two new shifts and transport
    the old Church tuple along the two child substitutions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptErasureScope Require Six.
From ManuscriptErasureSubstitute Require Import Frame Geometry Services RawWrites Answer.
From ManuscriptErasureSubstitute Require Product ProductShifts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Section Assemble.
Variables (G:list formula)(e:nat->term)(n k w v a b A B i j h g l r x y l' r' x' y':term).
Context (F:derives G(frame e))(kn:derives G(Le k n))(depth:derives G(Le n(e 10)))
 (lhs:derives G(Le A(e 10)))(rhs:derives G(Le B(e 10)))
 (sw:derives G(scoped(e 22)(e 23)n w))(sv:derives G(scoped(e 22)(e 23)(Succ n)v))
 (sa:derives G(scoped(e 22)(e 23)(Succ n)l))(sb:derives G(scoped(e 22)(e 23)(Succ(Succ n))r))
 (link:derives G(shifted(e 14)(e 15)w v))
 (na:derives G(original(e 3)(e 4)Natural[a;i]))(nb:derives G(original(e 3)(e 4)Natural[b;j]))
 (nh:derives G(original(e 3)(e 4)Natural[h;plus3 i]))(ng:derives G(original(e 3)(e 4)Natural[g;plus3 j]))
 (sx:derives G(shifted(e 3)(e 4)l x))(sy:derives G(shifted(e 3)(e 4)(lam dummy r)y))
 (sl:derives G(sub(e 10)(e 11)k w l l'))(sr:derives G(sub(e 10)(e 11)(Succ k)v r r'))
 (cl:derives G(erases(e 12)(e 13)n A l'))(cr:derives G(erases(e 12)(e 13)(Succ n)B r'))
 (sx':derives G(shifted(e 18)(e 19)l' x'))(sy':derives G(shifted(e 18)(e 19)(lam dummy r')y')).
Local Abbreviation up0 := (grow G e 2 5 ltac:(lia)F).
Local Abbreviation ext := (raw_size G e 5 F).
Local Abbreviation small row idx := (transitive _ _ _ _(within _ _ _ _ _ idx row)ext).
Local Abbreviation child row idx := (transitive _ _ _ _(within _ _ _ _ _ idx row)up0).
Local Abbreviation stored row idx := (within _ _ _ _ _ idx row).

Theorem assemble:derives G(result(e 20)(e 21)(e 12)(e 13)n k w(pi_code h g x y)(prod a b A B)).
Proof.
 pose(base:=get _ _ base_raw F);pose(sc:=get _ _ scope_raw F);pose(sh:=get _ _ shift_raw F);pose(md:=get _ _ target_raw F).
 pose(l0:=Services.literal G e 0 6 ltac:(vm_compute;lia)ltac:(lia)F).
 pose(l2:=Services.literal G e 2 3 ltac:(vm_compute;lia)ltac:(lia)F).
 pose(ra:=Services.copy G e 2 3 _ _ ltac:(lia)ltac:(lia)F sl);pose(rb:=Services.copy G e 2 3 _ _ ltac:(lia)ltac:(lia)F sr).
 pose(rs:=Services.copy G e 1 3 _ _ ltac:(lia)ltac:(lia)F sb).
 pose(fmd:=get _ _ base_price F).
 pose(dig:=transitive _ _ _ _(digits G e F)(grow G e 1 3 ltac:(lia)F)).
 pose(sc_lam:=ProductShifts.family_scope G(e 14)(e 15)(e 10)(Succ n)r base fmd dig
  (transitive _ _ _ _(within _ _ _ _ _ 0 sa)(grow G e 1 2 ltac:(lia)F))(within _ _ _ _ _ 2 sr)rs).
 apply(Answer.put _ _ _ _ _ _ _ _ _ _ (pi_code h g x' y')).
 - eapply(Product.church G(e 14)(e 15)(e 16)(e 17)(e 18)(e 19)(e 20)(e 21)
    base sc sh md (get _ _ scope_total F)(get _ _ shifts F)(get _ _ transport F)
    n k w v l r l' r' x y x' y' h g(plus3 i)(plus3 j)(e 10)(e 18)kn).
   + exact(Services.copy G e 1 4 _ _ ltac:(lia)ltac:(lia)F sw).
   + exact(Services.copy G e 1 3 _ _ ltac:(lia)ltac:(lia)F sa).
   + exact sc_lam.
   + exact(Services.copy G e 3 5 _ _ ltac:(lia)ltac:(lia)F link).
   + exact(from_source G e 5 _ _ ltac:(lia)F sx).
   + exact sx'.
   + exact(from_source G e 5 _ _ ltac:(lia)F sy).
   + exact sy'.
   + exact ra.
   + exact rb.
   + apply(slots _ _ [k;w;v;r;r']);exact(stored sl 0,(stored sl 1,(stored sr 1,(stored sr 2,(stored sr 3,tt))))).
   + exact fmd.
   + exact link.
   + exact(unary_code G e n w 3 ltac:(lia)F sw).
   + exact l2.
   + apply(slots _ _ [k;w;v;nc 0;h;g;x;y;x';y']).
     exact(child sl 0,(child sl 1,(child sr 1,(stored(Services.literal G e 0 5 ltac:(vm_compute;lia)ltac:(lia)F)0,
       (small nh 0,(small ng 0,(small sx 2,(small sy 2,(stored sx' 2,(stored sy' 2,tt)))))))))).
   + exact(get _ _ target_price F).
   + exact(grow G e 5 6 ltac:(lia)F).
   + exact(grow G e 3 6 ltac:(lia)F).
   + exact(unary_code G e (Succ n)v 6 ltac:(lia)F sv).
   + exact l0.
   + exact(from_source G e 6 _ _ ltac:(lia)F nh).
   + exact(from_source G e 6 _ _ ltac:(lia)F ng).
 - eapply(Six.product G (e 12)(e 13)(e 20)(e 21)(e 18)n a b A B i j h g l' r' x' y'(get _ _ target_six F)).
   + apply(slots _ _ [n;a;b;A;B;i;j;h;g;l';r';x';y']).
     exact(transitive _ _ _ _ depth up0,(small na 0,(small nb 0,(transitive _ _ _ _ lhs up0,(transitive _ _ _ _ rhs up0,
       (small na 1,(small nb 1,(small nh 0,(small ng 0,(child sl 3,(child sr 3,(stored sx' 2,(stored sy' 2,tt))))))))))))).
   + exact(transitive _ _ _ _(get _ _ target_price F)(get _ _ target_six_width F)).
   + exact cl.
   + exact cr.
   + exact(from_source G e 6 _ _ ltac:(lia)F na).
   + exact(from_source G e 6 _ _ ltac:(lia)F nb).
   + exact(from_source G e 6 _ _ ltac:(lia)F nh).
   + exact(from_source G e 6 _ _ ltac:(lia)F ng).
   + exact(Services.copy G e 5 6 _ _ ltac:(lia)ltac:(lia)F sx').
   + exact(Services.copy G e 5 6 _ _ ltac:(lia)ltac:(lia)F sy').
Qed.
End Assemble.
Print Assumptions assemble.
