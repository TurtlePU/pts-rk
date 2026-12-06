(** Open a physical product erasure anywhere in the joint finite model. The
    two recursive erasures are bounded by its carrier. Original Shift facts
    expose the domain and the abstraction over the dependent codomain. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticBinaryConstructors ArithmeticTreeDeductions
 ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticCallArguments ArithmeticNumericFiniteModel.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation first:=ArithmeticBinaryConstructors.binary_first.
Local Abbreviation second:=ArithmeticBinaryConstructors.binary_second.
Local Abbreviation field:=ArithmeticTreeDeductions.unary_injective.
Definition input a b A B i:=nth i [Zero;a;b;A;B] Zero.
Record product_view G V R m H n a b A B L (v:nat->term):Type:={
 domain_row:derives G(erases V H n A (v 9));
 codomain_row:derives G(erases V H (Succ n) B (v 10));
 domain_bound:derives G(Le(v 9)V);
 codomain_bound:derives G(Le(v 10)V);
 domain_rank:derives G(fact R m Natural [a;v 5]);
 codomain_rank:derives G(fact R m Natural [b;v 6]);
 domain_high:derives G(fact R m Natural [v 7;plus3(v 5)]);
 codomain_high:derives G(fact R m Natural [v 8;plus3(v 6)]);
 shifted_domain:derives G(fact R m Shift [Zero;v 9;v 11]);
 shifted_codomain:derives G(fact R m Shift [Zero;lam dummy (v 10);v 12]);
 whole:derives G(Eq (pi_code (v 7)(v 8)(v 11)(v 12)) L)
}.
Theorem open_product G V R m H n a b A B L Z (M:derives G(TypingProgram.model V R m H))
 (D:derives G(erases V H n (prod a b A B) L))
 (go:forall J f v,moves G J f->
 product_view J (rn f V)(rn f R)(rn f m)(rn f H)(rn f n)(rn f a)(rn f b)(rn f A)(rn f B)(rn f L)v ->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect_shape G V R m H n epi (input a b A B) L Z M D).
 intros J f v mv depth input_eq out [C O].
 pose proof(first _ _ _ _ _ _ input_eq)as spine.
 pose proof(first _ _ _ _ _ _ spine)as ranks.
 pose proof(field _ _ _ _ (first _ _ _ _ _ _ ranks))as da.
 pose proof(field _ _ _ _ (second _ _ _ _ _ _ ranks))as db.
 pose proof(second _ _ _ _ _ _ spine)as dom.
 pose proof(second _ _ _ _ _ _ input_eq)as cod.
 pose proof(C 0 _ _ eq_refl)as c0;pose proof(C 1 _ _ eq_refl)as c1.
 apply(go J f v mv);constructor.
 - exact (transport_input _ _ _ _ _ _ _ _ depth dom c0).
 - exact (transport_input _ _ _ _ _ _ _ _ (ArithmeticEquality.successor _ _ _ depth) cod c1).
 - apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 2 c0).
 - apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 2 c1).
 - eapply two_equal;[exact da|apply eq_reflexivity|exact(O 0 _ _ eq_refl)].
 - eapply two_equal;[exact db|apply eq_reflexivity|exact(O 1 _ _ eq_refl)].
 - exact(O 2 _ _ eq_refl).
 - exact(O 3 _ _ eq_refl).
 - exact(O 4 _ _ eq_refl).
 - exact(O 5 _ _ eq_refl).
 - exact out.
Defined.
Print Assumptions open_product.

From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning.
Lemma product_ren a b A B f:rn f(prod a b A B)=prod(rn f a)(rn f b)(rn f A)(rn f B).
Proof. exact (full_ren epi (input a b A B) f). Qed.
Lemma church_ren a b A B f:rn f(pi_code a b A B)=pi_code(rn f a)(rn f b)(rn f A)(rn f B).
Proof. exact(raw_ren epi (fun i=>nth i [Zero;Zero;Zero;Zero;Zero;Zero;Zero;a;b;Zero;Zero;A;B] Zero) f). Qed.
Lemma move_view G J f V R m H n a b A B L v (mv:moves G J f)
 (P:product_view G V R m H n a b A B L v):
 product_view J (rn f V)(rn f R)(rn f m)(rn f H)(rn f n)(rn f a)(rn f b)(rn f A)(rn f B)(rn f L)(acted f v).
Proof.
 destruct P;constructor;
 match goal with |- derives J ?goal =>
  multimatch goal with h:derives G _ |- _=>let x:=fresh in pose proof(mv _ h)as x;
   rewrite ?erases_ren,?fact_rename in x;cbn [rename_formula map rename_term] in x;
   rewrite ?church_ren,?ArithmeticBinaryConstructors.binary_rename in x;
   first[exact x|unfold lam in x;rewrite ArithmeticBinaryConstructors.binary_rename in x;exact x]
  end end.
Defined.
Definition church v:=pi_code(v 7)(v 8)(v 11)(v 12).
Definition signed V H n e L R:=fact H(Succ V) Tree [n;e;L;R].
Lemma signed_ren V H n e L R f:rename_formula f(signed V H n e L R)=signed(rn f V)(rn f H)(rn f n)(rn f e)(rn f L)(rn f R).
Proof. unfold signed;rewrite fact_rename;reflexivity. Qed.

(** Both constructor decompositions and the arbitrary signed certificate
    coexist in the innermost context. Its certificate field is preserved. *)
Theorem open_signed_products G V R m H n a b c d A B C D L U e Z
 (M:derives G(TypingProgram.model V R m H))
 (P:derives G(erases V H n (prod a b A B) L))(Q:derives G(erases V H n (prod c d C D) U))
 (E:derives G(signed V H n e L U))
 (go:forall J f, moves G J f->forall K g,moves J K g->forall v w,
   let t:=fun s=>rn g(rn f s) in
   product_view K (t V)(t R)(t m)(t H)(t n)(t a)(t b)(t A)(t B)(t L)v->
   product_view K (t V)(t R)(t m)(t H)(t n)(t c)(t d)(t C)(t D)(t U)w->
   derives K(signed (t V)(t H)(t n)(t e)(church v)(church w))->
   derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 eapply(open_product _ _ _ _ _ _ _ _ _ _ _ _ M P);intros J f v mv left.
 pose proof(mv _ M)as M1;rewrite model_ren in M1.
 pose proof(mv _ Q)as Q1;rewrite erases_ren,product_ren in Q1.
 pose proof(mv _ E)as E1;rewrite signed_ren in E1.
 eapply(open_product _ _ _ _ _ _ _ _ _ _ _ _ M1 Q1);intros K g w mg right.
 pose proof(move_view _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg left)as moved.
 pose proof(mg _ E1)as E2;rewrite signed_ren in E2.
 eapply (go J f mv K g mg _ w moved right).
 eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|apply eq_reflexivity|apply ArithmeticEquality.symmetry;exact(whole _ _ _ _ _ _ _ _ _ _ _ _ moved)|
 apply ArithmeticEquality.symmetry;exact(whole _ _ _ _ _ _ _ _ _ _ _ _ right)|exact E2].
Defined.
Print Assumptions open_signed_products.
