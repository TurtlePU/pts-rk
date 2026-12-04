(** Closure of the bounded signed family. Symmetry can query its child
    backwards. Transitivity uses the very same formation occurrence twice. *)
From ManuscriptSourceSix Require Export SignedFamily.
From ManuscriptArithmeticEquations Require Import EquationProgram.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation price:=Workspace.price.
Definition service (e:nat->term):=TypingProgram.model(e 3)(e 5)(e 6)(e 4).
Lemma service_ren e f:rename_formula f(service e)=service(act(rn f)e).
Proof. apply TypingViews.model_ren. Qed.
Lemma price_ren B f:rn f(price B)=price(rn f B).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma scopes G e t a (occ:derives G(selected e t a)):derives G(fact(e 5)(e 6)Scope[e 7;erased a]).
Proof. exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ occ))). Qed.
Definition local G e B:=(derives G(service e)*derives G(Le(price B)(e 3))*derives G(Le(e 7)B))%type.
Lemma move G e B J f (mv:extends G J f)(ctx:local G e B):local J(act(rn f)e)(rn f B).
Proof. destruct ctx as [[M P]N];repeat split.
 - rewrite <-service_ren;apply mv,M.
 - pose proof(mv _ P)as p;cbn[rename_formula]in p;rewrite price_ren in p;exact p.
 - exact(mv _ N).
Qed.
Lemma each G B a b (H:fits G B a b):derives G(Le(erased a)B)*derives G(Le(erased b)B).
Proof. split;[exact(H 4 ltac:(lia))|exact(H 9 ltac:(lia))]. Qed.
Definition site_fits G B a:=fits G B a a.
Local Ltac positions:=intros [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]] range;try lia.
Local Ltac use_bound H:=first[exact(H 0 ltac:(lia))|exact(H 1 ltac:(lia))|exact(H 2 ltac:(lia))|
 exact(H 3 ltac:(lia))|exact(H 4 ltac:(lia))|exact(H 5 ltac:(lia))|exact(H 6 ltac:(lia))|
 exact(H 7 ltac:(lia))|exact(H 8 ltac:(lia))|exact(H 9 ltac:(lia))].
Lemma swap G B a b (H:fits G B a b):fits G B b a.
Proof. positions;use_bound H. Qed.
Lemma middle_left G B a mid b (S:site_fits G B mid)(H:fits G B a b):fits G B a mid.
Proof. positions;first[use_bound H|use_bound S]. Qed.
Lemma middle_right G B a mid b (S:site_fits G B mid)(H:fits G B a b):fits G B mid b.
Proof. positions;first[use_bound H|use_bound S]. Qed.
Lemma move_site G B a J f (mv:extends G J f)(H:site_fits G B a):site_fits J(rn f B)(map_site(rn f)a).
Proof. positions;first[exact(mv _ (H 0 ltac:(lia)))|exact(mv _ (H 1 ltac:(lia)))|exact(mv _ (H 2 ltac:(lia)))|
 exact(mv _ (H 3 ltac:(lia)))|exact(mv _ (H 4 ltac:(lia)))]. Qed.
Lemma refl_at G e B l a (L:local G e B)(sel:derives G(selected e l a))(bound:derives G(Le(erased a)B)):
 derives G(answer e(price B)(erased a)(erased a)).
Proof. destruct L as [[M P]N];pose(v:=SignedRows.regs[e 7;erased a]).
 assert(S:Workspace.small G v B)by(unfold v;intros [|[|i]];cbn[SignedRows.regs nth];try assumption;destruct i;apply zero).
 pose(w:=EquationStorage.store G (e 3)(e 5)(e 6)(e 4) B refl v M S P (eq_reflexivity _ _)
 (and_intro _ _ _ (scopes _ _ _ _ sel)(eq_reflexivity _ _))).
 exact(SignedFamily.write _ _ _ _ _ _ (fst w)(EquationStorage.field _ _ _ _ _ _ w 1)).
Qed.
Lemma reverse_at G e B x y (L:local G e B)(X:derives G(Le x B))(Y:derives G(Le y B))
 (old:derives G(answer e B x y)):derives G(answer e(price B)y x).
Proof.
 eapply open_answer;[exact old|]. intros J f m p bound row;rewrite answer_ren,price_ren.
 destruct(move _ _ _ _ _ m L)as [[M P]N]. pose(X1:=m _ X);pose(Y1:=m _ Y).
 pose(v:=SignedRows.regs[rn f(e 7);p;rn f x;rn f y]).
 assert(S:Workspace.small J v(rn f B))by(unfold v;intros [|[|[|[|i]]]];cbn[SignedRows.regs nth];try assumption;destruct i;apply zero).
 pose(w:=EquationStorage.store _ _ _ _ _ _ sym v M S P (and_intro _ _ _ row(eq_reflexivity _ _))(eq_reflexivity _ _)).
 exact(SignedFamily.write _ _ _ _ _ _ (fst w)(EquationStorage.field _ _ _ _ _ _ w 1)).
Qed.
Lemma symmetry G e B l r (L:local G e B)(child:derives G(family e B B l r)):
 derives G(family e B(price B)r l).
Proof. apply introduce;intros J f m a b bound A D;rewrite price_ren.
 pose proof(m _ child)as C;rewrite family_ren in C.
 pose(pair:=each _ _ _ _ bound).
 exact(reverse_at _ _ _ _ _ (move _ _ _ _ _ m L)(snd pair)(fst pair)
  (read _ _ _ _ _ _ _ _ C (swap _ _ _ _ bound) D A)).
Qed.
Lemma join_codes G e B x u y p q (L:local G e B)(X:derives G(Le x B))(U:derives G(Le u B))(Y:derives G(Le y B))
 (P:derives G(Le p B))(Q:derives G(Le q B))(left:derives G(SignedRows.row(e 3)(e 4)(e 7)p x u))
 (right:derives G(SignedRows.row(e 3)(e 4)(e 7)q u y)):derives G(answer e(price B)x y).
Proof. destruct L as [[M room]N]. pose(v:=SignedRows.regs[e 7;p;q;x;u;y]).
 assert(S:Workspace.small G v B)by(unfold v;intros [|[|[|[|[|[|i]]]]]];cbn[SignedRows.regs nth];try assumption;destruct i;apply zero).
 pose(w:=EquationStorage.store _ _ _ _ _ _ trans v M S room
 (and_intro _ _ _ left(and_intro _ _ _ right(eq_reflexivity _ _)))(eq_reflexivity _ _)).
 exact(SignedFamily.write _ _ _ _ _ _ (fst w)(EquationStorage.field _ _ _ _ _ _ w 1)).
Qed.
Lemma join_at G e B x u y (L:local G e B)(X:derives G(Le x B))(U:derives G(Le u B))(Y:derives G(Le y B))
 (left:derives G(answer e B x u))(right:derives G(answer e B u y)):derives G(answer e(price B)x y).
Proof.
 eapply open_answer;[exact left|]. intros J f m p P rp;rewrite answer_ren,price_ren.
 pose proof(m _ right)as R;rewrite answer_ren in R.
 eapply open_answer;[exact R|]. intros K j k q Q rq;rewrite answer_ren,price_ren.
 pose proof(k _ rp)as old;unfold SignedRows.row in old;rewrite fact_rename in old.
 eapply join_codes;[exact(move _ _ _ _ _ k(move _ _ _ _ _ m L))|exact(k _ (m _ X))|
 exact(k _ (m _ U))|exact(k _ (m _ Y))|exact(k _ P)|exact Q|exact old|exact rq].
Qed.
Theorem transitivity G e B l t r mid (L:local G e B)(S:site_fits G B mid)(chosen:derives G(selected e t mid))
 (left:derives G(family e B B l t))(right:derives G(family e B B t r)):derives G(family e B(price B)l r).
Proof. apply introduce;intros J f m a b bound A D;rewrite price_ren.
 pose proof(m _ left)as F;pose proof(m _ right)as H;rewrite family_ren in F,H.
 pose proof(m _ chosen)as U;rewrite sel_ren in U. pose(size:=move_site _ _ _ _ _ m S).
 pose(pair:=each _ _ _ _ bound). eapply join_at;[exact(move _ _ _ _ _ m L)|exact(fst pair)|exact(size 4 ltac:(lia))|exact(snd pair)| |].
 - eapply read;[exact F|exact(middle_left _ _ _ _ _ size bound)|exact A|exact U].
 - eapply read;[exact H|exact(middle_right _ _ _ _ _ size bound)|exact U|exact D].
Qed.
Print Assumptions refl_at.
Print Assumptions symmetry.
Print Assumptions transitivity.
