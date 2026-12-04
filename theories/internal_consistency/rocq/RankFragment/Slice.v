(** Every listed separation predicate holds on each capped domain supported by the ambient menu. The witness stays below the rank of the original base. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From ClosedGen Require Physical.
From RankCut Require Names Arithmetic.
From RankPrefix Require Bank Policy Family Bounded.
From RankFragment Require Import Reading Tuple Reference Assignment Binder Separation Limited.
From RankFragment Require Observer Filter Maximum SliceBinder.
From UniformTarget Require Cut.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Lemma agree p:forall {n}(t:term n)(v w:nat->name n),(forall j,j<width p->v j=w j)->Limited.eval t v p=Limited.eval t w p.
Proof. induction p as[a b|j a|[|j] a b|j a b c|p hp q hq|p hp|p hp];intros n t v w eq;cbn [width]in eq;cbn [Limited.eval at_name];try reflexivity.
 - rewrite (term_agree v w a),(term_agree v w b);[reflexivity|intros;apply eq;lia|intros;apply eq;lia].
 - rewrite (term_agree v w a),(term_agree v w b);[reflexivity|intros;apply eq;lia|intros;apply eq;lia].
 - rewrite(hp _ t v w),(hq _ t v w);[reflexivity|intros;apply eq;lia|intros;apply eq;lia].
 - now rewrite (hp _ t v w eq).
 - f_equal;f_equal;f_equal;apply hp;intros [|j] small;[reflexivity|];unfold Reading.extend,L.push;now rewrite eq by lia.
Qed.
Lemma relevant {n}(t:term n)p (x:name n)(v:nat->name n):
 Limited.eval t(L.push x(Filter.parameters(fields(width p)v)))p=Limited.eval t(L.push x v)p.
Proof. apply agree;intros [|i] small;[reflexivity|]. unfold L.push;rewrite coordinate,(proj2(Nat.ltb_lt i(width p)) ltac:(lia));reflexivity. Qed.
Definition fits {n} G (t:term n)(v:nat->name n):=forall i,SliceBinder.admitted G t(v i).
Lemma ambient {n} G menu(t:term n)(x:name n)(cap:derives G(Bank.range menu t))(ok:SliceBinder.admitted G t x):
 holds G menu x.
Proof. exact(conjunction_intro _ _ _ _ (lhs ok)(Bank.inherit _ menu t _ cap(rhs ok))). Qed.
Lemma term_fits {n} G(t:term n)v a(fit:fits G t v):
 SliceBinder.admitted G t(term_at v(Bounded.term_of a)).
Proof. induction a;[apply fit|];cbn [Bounded.term_of term_at].
 apply conjunction_intro;[apply(RankExt.Law.full _ (fst(term_at v(Bounded.term_of a))));exact(lhs IHa)|exact(rhs IHa)]. Qed.
Theorem separation {n} G ps p a(v:nat->name n)(t:name n)(listed:In(Maximum.pattern p)ps)
 (cl:derives G(Virtual.closed Stopped.law))(cap:holds G(Family.menu ps)t)(args:fits G(snd t)v):
 derives G(Limited.eval(snd t)v(Theories.separation_formula(Bounded.term_of a)p)).
Proof.
 set(menu:=Family.menu ps);set(b:=term_at v(Bounded.term_of a));set(word:=Physical.pack(snd t::fields(width p)v)).
 pose(fit:=term_fits _ (snd t)v a args);pose(base:=ambient G menu _ b(rhs cap)fit).
 apply(Subset.bounded_choice G ps (Maximum.pattern p)(fst b)(snd b)word _ listed base).
 intros m J f inc y r nm fee row;rewrite SliceBinder.ren.
 pose(c1:=Binder.same_name menu G J f inc t cap).
 pose(ord:=RankCut.Geometry.order_rank _ _ _ (rank _ menu _ _ c1)).
 assert(bf:derives J(less_equal(trename f(snd b))(trename f(snd t)))).
 { exact(Moves.proof _ _ (rhs fit) _ f J inc). }
 pose(sel:=conjunction_intro _ _ _ _ (lhs nm)(Cut.below_twice _ _ _ _ ord bf fee)).
 apply(SliceBinder.choose _ _ J (move f v)(y,r) sel).
 apply SliceBinder.introduce;intros k K g inc2 x nx.
 set(s:=fun i=>g(f i));pose(incl:=comp_inc _ _ _ f g inc inc2).
 cbn [map_pair snd]in nx|-*;rewrite (Moves.term_comp _ f g s (fun _=>eq_refl)) in nx|-*.
 pose(c2:=Binder.same_name menu G K s incl t cap);pose(full:=ambient K menu _ x (rhs c2)nx).
 pose(kt:=rhs(Names.fields K _ _ (rank _ menu _ _ c2))).
 pose(eq:=Maximum.raw K menu p (trename s(snd t))x(move s v)
 (Stabilizer.closed_move _ _ _ _ _ incl cl)full
 (fun i=>Binder.same_name _ G K s incl _ (ambient G menu _ _ (rhs cap)(args i)))kt).
 rewrite relevant in eq.
 pose(bits:=Moves.proof _ _ row _ g K inc2);rewrite Subset.exact_ren in bits.
 rewrite !(Moves.term_comp _ f g s (fun _=>eq_refl))in bits.
 unfold word in bits;rewrite Physical.pack_ren in bits;cbn [map]in bits;rewrite Assignment.moved in bits.
 pose(na:=Binder.same_name menu G K s incl b base).
 pose(ny:=Binder.same_name menu J K g inc2 (y,r) nm).
 pose(result:=Separation.compare K menu (Maximum.pattern p) x (map_pair(trename s)b)(map_pair(trename g)(y,r))_
   (Limited.eval (trename s(snd t))(L.push x(move s v))p) full na ny bits eq).
 set(u:=L.push x (move g (L.push(y,r)(move f v)))).
 assert(old:term_at u(H.ren_term(fun j=>S(S j))(Bounded.term_of a))=map_pair(trename s)b).
 { unfold b;rewrite <-(term_move s v (Bounded.term_of a));apply term_ren;intro i;exact(comp_move f g v i). }
 assert(pred:Limited.eval (trename s(snd t)) u(H.ren(H.up_ren S)p)=Limited.eval (trename s(snd t))(L.push x(move s v))p).
 { apply SliceBinder.rename;intros [|i];[reflexivity|exact(comp_move f g v i)]. }
 change(derives K(hand(implication(edge x (map_pair(trename g)(y,r)))
       (hand(edge x(term_at u(H.ren_term(fun j=>S(S j))(Bounded.term_of a))))(Limited.eval (trename s(snd t)) u(H.ren(H.up_ren S)p))))
       (implication(hand(edge x(term_at u(H.ren_term(fun j=>S(S j))(Bounded.term_of a))))(Limited.eval (trename s(snd t)) u(H.ren(H.up_ren S)p)))
       (edge x (map_pair(trename g)(y,r)))))).
 now rewrite old,pred.
Qed.
Print Assumptions separation.
