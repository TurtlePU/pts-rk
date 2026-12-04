(** Write the literal Hw separation axiom using the subset selected by R.
    Parameter agreement is required only for the predicate evaluated at an
    observer; the set witness is chosen by the numerical construction. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelChoice Require Moves.
From HierarchyTest Require Graphs.
From RankPrefix Require Bank Policy Family.
From RankFragment Require Import Reading Reference Binder Subset.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition semantic {n} menu G (w:term n) p (v:nat->name n) q:=
 forall m J (f:Fin n->Fin m),Moves.include G J f->forall x:name m,holds J menu x->
 derives J(iff(Policy.meaning p(fst x)(trename f w))(at_name menu(L.push x (move f v))q)).
Lemma term_move {n m}(f:Fin n->Fin m)v t:
 term_at(move f v)t=map_pair(trename f)(term_at v t).
Proof. induction t as[i|i|[|i]t ih|i a b];cbn;auto;now rewrite ih. Qed.
Lemma comp_move {n m k}(f:Fin n->Fin m)(g:Fin m->Fin k)v i:
 move g(move f v)i=move(fun j=>g(f j))v i.
Proof. unfold move,map_pair;cbn;f_equal;apply Moves.term_comp;reflexivity. Qed.
Lemma comp_inc {n m k} G J K(f:Fin n->Fin m)(g:Fin m->Fin k):
 Moves.include G J f->Moves.include J K g->Moves.include G K(fun i=>g(f i)).
Proof. intros a b F h;rewrite <-(Moves.form_comp F _ _ f g _ (fun _=>eq_refl));apply b,a,h. Qed.
Definition edge {n}(x y:name n):=Graphs.member(fst x)(snd x)(fst y)(snd y).
Lemma compare {n} G menu p (x a y:name n)(w:term n) P
 (nx:holds G menu x)(na:holds G menu a)(ny:holds G menu y)
 (bits:derives G(Subset.exact p(fst a)w(fst y)))
 (agree:derives G(iff(Policy.meaning p(fst x)w)P)):
 derives G(hand(implication(edge x y)(hand(edge x a)P))(implication(hand(edge x a)P)(edge x y))).
Proof.
 pose(row:=Subset.at_bit p G _ _ _ (fst x)bits).
 apply Binder.pair;apply implication_intro.
 - pose(hit:=implication_elim _ _ _ _ (under _ _ _ (lhs row))
     (member_bit _ menu x y(under _ _ _ nx)(under _ _ _ ny)(here_rule _ _))).
   apply Binder.pair;[exact(bit_member _ menu x a(under _ _ _ nx)(under _ _ _ na)(lhs hit))|].
   exact(implication_elim _ _ _ _ (under _ _ _ (lhs agree))(rhs hit)).
 - apply(bit_member _ menu x y(under _ _ _ nx)(under _ _ _ ny)).
   eapply implication_elim;[exact(under _ _ _ (rhs row))|apply conjunction_intro].
   + eapply(member_bit _ menu x a(under _ _ _ nx)(under _ _ _ na));apply(Binder.fst_hand _ _ P),here_rule.
   + eapply implication_elim;[exact(under _ _ _ (rhs agree))|apply(Binder.snd_hand _ (edge x a)),here_rule].
Qed.
Theorem axiom_with {n} G menu p t q(v:nat->name n)(w:term n)
 (base:holds G menu(term_at v t))(agreement:semantic menu G w p v q)
 (select:forall Z,Subset.use G menu p(fst(term_at v t))w Z->derives G Z):
 derives G(at_name menu v(Theories.separation_formula t q)).
Proof. set(a:=term_at v t);apply select.
 intros m J f inc y r nm row;rewrite Binder.ren.
 apply(Binder.choose menu _ J (move f v)(y,r) nm).
 apply Binder.introduce;intros k K g inc2 x nx.
 set(s:=fun i=>g(f i));pose(incl:=comp_inc _ _ _ f g inc inc2).
 pose(eq:=agreement k K s incl x nx).
 pose(bits:=Moves.proof _ _ row _ g K inc2);rewrite Subset.exact_ren in bits.
 rewrite !(Moves.term_comp _ f g s (fun _=>eq_refl))in bits.
 pose(na:=Binder.same_name menu G K s incl a base).
 pose(ny:=Binder.same_name menu J K g inc2 (y,r) nm).
 pose(result:=compare K menu p x (map_pair(trename s)a)(map_pair(trename g)(y,r))(trename s w)
   (at_name menu(L.push x(move s v))q) nx na ny bits eq).
 set(u:=L.push x (move g (L.push(y,r)(move f v)))).
 assert(old:term_at u(H.ren_term(fun j=>S(S j))t)=map_pair(trename s)a).
 { unfold a;rewrite <-(term_move s v t);apply term_ren;intro i;exact(comp_move f g v i). }
 assert(pred:at_name menu u(H.ren(H.up_ren S)q)=at_name menu(L.push x(move s v))q).
 { apply Reading.rename;intros [|i];[reflexivity|exact(comp_move f g v i)]. }
 change(derives K(hand(implication(edge x (map_pair(trename g)(y,r)))
       (hand(edge x(term_at u(H.ren_term(fun j=>S(S j))t)))(at_name menu u(H.ren(H.up_ren S)q))))
       (implication(hand(edge x(term_at u(H.ren_term(fun j=>S(S j))t)))(at_name menu u(H.ren(H.up_ren S)q)))
       (edge x (map_pair(trename g)(y,r)))))).
 now rewrite old,pred.
Qed.
Theorem axiom_at {n} G ps p t q(v:nat->name n)(w:term n)(listed:In p ps)
 (base:holds G (Family.menu ps)(term_at v t))(agreement:semantic (Family.menu ps)G w p v q):
 derives G(at_name(Family.menu ps)v(Theories.separation_formula t q)).
Proof. apply(axiom_with G _ p t q v w base agreement);intros;apply(Subset.choose G ps p _ _ w _ listed base);assumption. Qed.
Print Assumptions axiom_at.
