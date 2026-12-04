(** The actual four grade rows and two stored shifts in a product erasure,
    carried through the bounded existential choices for its children. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Frame Geometry Services RawWrites Answer AnswerViews ChildrenAnswers.
From ManuscriptErasureSubstitute Require ProductShifts ProductJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Record inputs G e n k w v (a:nat->term) A B:Type:=evidence {
 fees:derives G(frame e); cut:derives G(Le k n); depth:derives G(Le n(e 10));
 domain_size:derives G(Le A(e 10)); body_size:derives G(Le B(e 10));
 old_scope:derives G(scoped(e 22)(e 23)n w); new_scope:derives G(scoped(e 22)(e 23)(Succ n)v);
 domain_scope:derives G(scoped(e 22)(e 23)(Succ n)(a 9)); body_scope:derives G(scoped(e 22)(e 23)(Succ(Succ n))(a 10));
 link:derives G(shifted(e 14)(e 15)w v);
 first_grade:derives G(original(e 3)(e 4)Natural[a 1;a 5]); second_grade:derives G(original(e 3)(e 4)Natural[a 2;a 6]);
 first_high:derives G(original(e 3)(e 4)Natural[a 7;plus3(a 5)]); second_high:derives G(original(e 3)(e 4)Natural[a 8;plus3(a 6)]);
 domain_shift:derives G(shifted(e 3)(e 4)(a 9)(a 11)); body_shift:derives G(shifted(e 3)(e 4)(lam dummy(a 10))(a 12))
}.
Arguments fees {G e n k w v a A B} _.
Arguments cut {G e n k w v a A B} _.
Arguments depth {G e n k w v a A B} _.
Arguments domain_size {G e n k w v a A B} _.
Arguments body_size {G e n k w v a A B} _.
Arguments old_scope {G e n k w v a A B} _.
Arguments new_scope {G e n k w v a A B} _.
Arguments domain_scope {G e n k w v a A B} _.
Arguments body_scope {G e n k w v a A B} _.
Arguments link {G e n k w v a A B} _.
Arguments first_grade {G e n k w v a A B} _.
Arguments second_grade {G e n k w v a A B} _.
Arguments first_high {G e n k w v a A B} _.
Arguments second_high {G e n k w v a A B} _.
Arguments domain_shift {G e n k w v a A B} _.
Arguments body_shift {G e n k w v a A B} _.
Lemma link_ren W R u v f:rename_formula f(shifted W R u v)=shifted(rn f W)(rn f R)(rn f u)(rn f v).
Proof. unfold shifted,original;rewrite fact_rename;reflexivity. Qed.
Lemma pi_ren h j x y f:rn f(pi_code h j x y)=pi_code(rn f h)(rn f j)(rn f x)(rn f y).
Proof. unfold pi_code,TypingProgram.tuple,lam,ap,sort,var;repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|
 rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Lemma prod_ren h j x y f:rn f(prod h j x y)=prod(rn f h)(rn f j)(rn f x)(rn f y).
Proof. unfold prod,ap,sort;repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Lemma move G J f e n k w v a A B (mv:moves G J f)(p:inputs G e n k w v a A B):
 inputs J(Frame.mapped(rn f)e)(rn f n)(rn f k)(rn f w)(rn f v)(Frame.mapped(rn f)a)(rn f A)(rn f B).
Proof.
 destruct p as [F K N A0 B0 sw sv sa sb l na nb nh ng sx sy].
 constructor.
 - pose proof(mv _ F)as c;rewrite frame_ren in c;exact c.
 - exact(mv _ K).
 - exact(mv _ N).
 - exact(mv _ A0).
 - exact(mv _ B0).
 - pose proof(mv _ sw)as c;rewrite scope_ren in c;exact c.
 - pose proof(mv _ sv)as c;rewrite scope_ren in c;exact c.
 - pose proof(mv _ sa)as c;rewrite scope_ren in c;exact c.
 - pose proof(mv _ sb)as c;rewrite scope_ren in c;exact c.
 - pose proof(mv _ l)as c;rewrite link_ren in c;exact c.
 - pose proof(mv _ na)as c;unfold original in c;rewrite fact_rename in c;exact c.
 - pose proof(mv _ nb)as c;unfold original in c;rewrite fact_rename in c;exact c.
 - pose proof(mv _ nh)as c;unfold original in c;rewrite fact_rename in c;exact c.
 - pose proof(mv _ ng)as c;unfold original in c;rewrite fact_rename in c;exact c.
 - pose proof(mv _ sx)as c;rewrite link_ren in c;exact c.
 - pose proof(mv _ sy)as c;rewrite link_ren in c;unfold lam in c;rewrite ArithmeticBinaryConstructors.binary_rename in c;exact c.
Qed.

Definition complete G e n k w v a A B x y (p:inputs G e n k w v a A B)
 (sl:derives G(sub(e 10)(e 11)k w(a 9)x))(cl:derives G(erases(e 12)(e 13)n A x))
 (sr:derives G(sub(e 10)(e 11)(Succ k)v(a 10)y))(cr:derives G(erases(e 12)(e 13)(Succ n)B y)):
 derives G(result(e 20)(e 21)(e 12)(e 13)n k w(pi_code(a 7)(a 8)(a 11)(a 12))(prod(a 1)(a 2)A B)).
Proof.
 pose(F:=fees p).
 pose(s:=ProductShifts.scopes G(e 14)(e 15)(e 16)(e 17)n k w v(a 9)(a 10)x y (get _ _ base_raw F)(get _ _ scope_raw F)
 (get _ _ scope_total F)(get _ _ scope_price F)(transitive _ _ _ _(digits G e F)(grow G e 1 4 ltac:(lia)F))(cut p)
 (transitive _ _ _ _(depth p)(get _ _ answer_base F))
 (Services.copy G e 1 4 _ _ ltac:(lia)ltac:(lia)F(old_scope p))(Services.copy G e 1 4 _ _ ltac:(lia)ltac:(lia)F(new_scope p))
 (Services.copy G e 1 3 _ _ ltac:(lia)ltac:(lia)F(domain_scope p))(Services.copy G e 1 3 _ _ ltac:(lia)ltac:(lia)F(body_scope p))
 (Services.copy G e 2 3 _ _ ltac:(lia)ltac:(lia)F sl)(Services.copy G e 2 3 _ _ ltac:(lia)ltac:(lia)F sr)).
 eapply(ProductShifts.pair _ _ _ _ _ _ _ _ _ (get _ _ scope_raw F)(get _ _ shift_raw F)(get _ _ shifts F)s).
 intros J f x' y' mv left right;rewrite result_ren,pi_ren,prod_ren.
 pose(q:=move _ _ _ _ _ _ _ _ _ _ _ mv p).
 pose proof(mv _ sl)as l;pose proof(mv _ sr)as r;rewrite sub_ren in l,r.
 pose proof(mv _ cl)as c;pose proof(mv _ cr)as d;rewrite erases_ren in c,d.
 eapply(ProductJoin.assemble J(Frame.mapped(rn f)e));[exact(fees q)|exact(cut q)|exact(depth q)|exact(domain_size q)|exact(body_size q)|
 exact(old_scope q)|exact(new_scope q)|exact(domain_scope q)|exact(body_scope q)|exact(link q)|exact(first_grade q)|exact(second_grade q)|
 exact(first_high q)|exact(second_high q)|exact(domain_shift q)|exact(body_shift q)|exact l|exact r|exact c|exact d|exact left|exact right].
Qed.
Definition joined G e n k w v a A B (p:inputs G e n k w v a A B)
 (left:derives G(result(e 10)(e 11)(e 12)(e 13)n k w(a 9)A))
 (right:derives G(result(e 10)(e 11)(e 12)(e 13)(Succ n)(Succ k)v(a 10)B)):
 derives G(result(e 20)(e 21)(e 12)(e 13)n k w(pi_code(a 7)(a 8)(a 11)(a 12))(prod(a 1)(a 2)A B)).
Proof.
 eapply(read_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right);intros J f x y mv sl cl sr cr.
 rewrite result_ren,pi_ren,prod_ren;exact(complete _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ _ mv p)sl cl sr cr).
Qed.
Print Assumptions joined.
