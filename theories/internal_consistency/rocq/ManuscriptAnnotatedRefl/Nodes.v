From Stdlib Require Import List Lia.
From ManuscriptAnnotatedRefl Require Import State.
From ManuscriptDeletionSeed Require SeedRows SeedConstructors SeedProduct.
From ManuscriptErasureScope Require Six.
From ManuscriptArithmeticPass Require RawViews DegreeProgram Workspace.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunctionViews.
From AgreementIntegration Require AgreementProductView.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticScopeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts TypingProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Import State.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=ArithmeticBinaryConstructors.PiNode.
Local Abbreviation appnode:=ArithmeticBinaryConstructors.AppNode.
Local Abbreviation lamnode:=ArithmeticBinaryConstructors.LamNode.
Definition numeral_row e a i:=fact(e 9)(Succ(e 0))Natural[a;i].
Lemma scoped_ren e n t f:rename_formula f(sc e n t)=sc(act f e)(rn f n)(rn f t).
Proof. apply RawViews.sc_ren. Qed.
Lemma number_ren e a i f:rename_formula f(numeral_row e a i)=numeral_row(act f e)(rn f a)(rn f i).
Proof. unfold numeral_row;rewrite fact_rename;reflexivity. Qed.
Definition leaf (variable:bool)a:=if variable then var a else sort a.
Lemma number G e n b a Z (F:derives G(frame e))(s:derives G(sc e n(leaf b a)))
 (use:forall J f,mv G J f->forall i,derives J(numeral_row(act f e)(rn f a)i)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RawViews.open_scope G(e 0)(e 9)n(leaf b a) _ (and_left _ _ _ F)s);intros J f m q x y eq fields.
 destruct b,q;unfold leaf,var,sort in eq;rewrite ArithmeticArgumentPruning.unary_rename in eq;
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eq];discriminate].
 all:apply(use J f m y);eapply two_equal;[eapply ArithmeticTreeDeductions.unary_injective;exact eq|apply eq_reflexivity|exact fields].
Qed.
Ltac moved H m :=
 pose proof(m _ H)as tmp;clear H;rename tmp into H;
 first[rewrite State.moved in H|rewrite scoped_ren in H|rewrite number_ren in H|rewrite State.result_ren in H|
 rewrite ErasureFunctionViews.erases_ren in H];
 try rewrite !AgreementProductView.product_ren in H;
 try (unfold sort,var,lam,ap in H;rewrite ?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in H).
Ltac advance G m:=repeat match goal with H:derives ?J _|-_=>constr_eq G J;moved H m end.
Ltac goal_move:=rewrite result_ren;try rewrite !AgreementProductView.product_ren;
 try(unfold sort,var,lam,ap;rewrite ?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename).
Lemma var_at G e n a i (F:derives G(frame e))(scope:derives G(sc e n(var a)))(num:derives G(numeral_row e a i)):
 derives G(result e n(var a)).
Proof.
 apply(State.emit _ _ _ _ F scope). pose(f:=funds _ _ F). pose(p:=seed e).
 eapply(SeedRows.write G p n(var a)(var a)f);[exact(field _ _ _ _ 0 F scope)|exact(field _ _ _ _ 1 F scope)|].
 eapply(Six.variable G _ _ _ _ (SeedRows.budget p) n a i (SeedRows.six _ _ f)).
 - unfold Six.slots;intros [|[|[|j]]];cbn[nth];first[apply(SeedRows.grow _ p);exact(field _ _ _ _ 0 F scope)|
 apply(SeedRows.grow _ p);exact(field _ _ _ _ 0 F num)|apply(SeedRows.grow _ p);exact(field _ _ _ _ 1 F num)|destruct j;apply zero].
 - exact(SeedRows.room _ _ f).
 - exact(SeedRows.include_raw _ _ _ _ f(copy _ _ _ _ F num)).
 - exact(ArithmeticScopeViews.variable_bound _ _ _ _ _ _(and_left _ _ _ F)scope num).
Qed.
Theorem atomic G e n b a(F:derives G(frame e))(scope:derives G(sc e n(leaf b a))):derives G(result e n(leaf b a)).
Proof.
 eapply(number _ _ _ _ _ _ F scope);intros J f m i num;destruct b;unfold leaf in *;goal_move;advance G m.
 - exact(var_at _ _ _ _ i F scope num).
 - apply(State.emit _ _ _ _ F scope). eapply(SeedConstructors.universe _ _ _ _ i (funds _ _ F)).
   + exact(field _ _ _ _ 0 F scope).
   + exact(field _ _ _ _ 1 F scope).
   + exact(copy _ _ _ _ F num).
Qed.
Definition part G e q n A B(F:derives G(frame e))(s:derives G(sc e n(binary(ArithmeticBinaryConstructors.tag q) A B))):=
 ArithmeticScopeViews.node_children G q _ _ n A B(and_left _ _ _ F)s.
Theorem binary_case G e (binder:bool) n A B (q:=if binder then lamnode else appnode)
 (F:derives G(frame e))(s:derives G(sc e n(binary(ArithmeticBinaryConstructors.tag q)A B)))
 (l:derives G(result e n A))(r:derives G(result e(ArithmeticBinaryConstructors.next q n)B)):
 derives G(result e n(binary(ArithmeticBinaryConstructors.tag q)A B)).
Proof.
 pose(parts:=part _ _ q _ _ _ F s). pose(sl:=and_left _ _ _ parts). pose(sr:=and_right _ _ _ parts).
 pose(h:=widen _ _ _ _ F sl l). pose(k:=widen _ _ _ _ F sr r).
 eapply(State.emit _ _ _ _ F s);destruct binder;
 first[eapply SeedConstructors.abstraction|eapply SeedConstructors.application];
 first[exact(funds _ _ F)|exact(field _ _ _ _ 0 F s)|exact(field _ _ _ _ 1 F s)|
 exact(field _ _ _ _ 1 F sl)|exact(field _ _ _ _ 1 F sr)|exact h|exact k].
Qed.
Definition front a b A:=ap(ap(sort a)(sort b))A.
Definition dom G e n a b A B(F:derives G(frame e))(s:derives G(sc e n(prod a b A B))):=
 part _ _ pi n(front a b A)B F s.
Definition left_scope G e n a b A B(F:derives G(frame e))(s:derives G(sc e n(prod a b A B))):=
 and_right _ _ _(part _ _ appnode _ _ _ F(and_left _ _ _(dom _ _ _ _ _ _ _ F s))).
Lemma ranks G e n a b A B(F:derives G(frame e))(s:derives G(sc e n(prod a b A B))):
 derives G(And(sc e n(sort a))(sc e n(sort b))).
Proof.
 exact(part _ _ appnode _ _ _ F(and_left _ _ _(part _ _ appnode _ _ _ F(and_left _ _ _(dom _ _ _ _ _ _ _ F s))))).
Qed.
Theorem product G e n a b A B (F:derives G(frame e))(s:derives G(sc e n(prod a b A B)))
 (l:derives G(result e n A))(r:derives G(result e(Succ n)B)):derives G(result e n(prod a b A B)).
Proof.
 pose(scopes:=ranks _ _ _ _ _ _ _ F s);pose(sa:=and_left _ _ _ scopes);pose(sb:=and_right _ _ _ scopes);clearbody sa sb;clear scopes.
 eapply(number G e n false a _ F sa);intros J f m i ni;clear sa;advance G m;goal_move.
 eapply(number J (act f e)(rn f n)false(rn f b)_ F sb);intros I g u j nj;clear sb;advance J u;goal_move.
 eapply(State.read _ _ _ _ _ l);intros K h v x xc;clear l;advance I v;goal_move.
 eapply(State.read _ _ _ _ _ r);intros L k w y yc;clear r;advance K w;goal_move.
 eapply(State.emit _ _ _ _ F s). eapply(SeedProduct.product _ _ _ _ _ _ _ _ _ (rn k x) y (funds _ _ F));
 first[exact(field _ _ _ _ 0 F s)|exact(field _ _ _ _ 1 F s)|exact xc|exact yc|
 exact(copy _ _ _ _ F ni)|exact(copy _ _ _ _ F nj)].
Qed.
Print Assumptions atomic.
Print Assumptions binary_case.
Print Assumptions product.
