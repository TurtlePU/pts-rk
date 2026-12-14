(** Any two arithmetic search menus agree on membership-bounded Hw formulas
    at common parameters. Quantifiers may nest through the hierarchy function. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require Branch.
From ModelChoice Require Moves.
From RankExt Require Gate Law.
From RankPrefix Require Bank Sentences.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Module L:=HierarchyTest.Language.
Inductive object:=slot(i:nat)|level(t:object).
Fixpoint term_of t:=match t with slot i=>H.Var i|level t=>Theories.vh(term_of t)end.
Fixpoint shift t:=match t with slot i=>slot(S i)|level t=>level(shift t)end.
Inductive test:=same(a b:object)|member(a b:object)|implies(p q:test)|denies(p:test)|every(a:object)(p:test).
Fixpoint formula_of p:=match p with
|same a b=>H.Eq(term_of a)(term_of b)|member a b=>Theories.mem(term_of a)(term_of b)
|implies p q=>H.Imp(formula_of p)(formula_of q)|denies p=>H.Not(formula_of p)
|every a p=>H.All(H.Imp(Theories.mem(H.Var 0)(term_of(shift a)))(formula_of p))end.
Definition coordinates:=nat->nat*nat.
Definition regs(r:coordinates)i:=(V(fst(r i)),V(snd(r i))).
Fixpoint point (r:coordinates) t:nat*nat:=match t with slot i=>r i|level t=>let k:=snd(point r t)in(k,k)end.
Lemma literal r t:L.value(regs r)(term_of t)=(V(fst(point r t)),V(snd(point r t))).
Proof. induction t;[reflexivity|cbn;rewrite IHt;reflexivity]. Qed.
Lemma under_point (r:coordinates) v t:point(L.push v r)(shift t)=point r t.
Proof. induction t;cbn;congruence. Qed.
Definition below(r:coordinates) f:=forall i,fst(r i)<f /\ snd(r i)<f.
Definition named {n} G menu (e:nat->term n) (r:coordinates):=forall i,
 derives G(Bank.name menu(e(fst(r i)))(e(snd(r i)))).
Definition at_point {n} G menu (e:nat->term n) r t (ok:named G menu e r):
 derives G(Bank.name menu(e(fst(point r t)))(e(snd(point r t)))).
Proof. induction t;[apply ok|apply conjunction_intro;[apply(Law.full _ (e(fst(point r t))));exact(conjunction_left _ _ _ _ IHt)|exact(conjunction_right _ _ _ _ IHt)]]. Qed.
Lemma weaken_named {n} G menu e r (h:@named n G menu e r) F:named(F::G)menu e r.
Proof. intro i;apply under,h. Qed.
Local Notation "'sh' t":=(trename fsucc t)(at level 10).
Lemma fresh_body {n} G F (u:@derives n G(universal F)):derives(map(frename fsucc)G)F.
Proof. rewrite <-Branch.open_fresh;apply(universal_elim _ _ _ (variable fzero)).
 exact(Moves.proof _ _ u _ fsucc _ (fun F H=>in_map _ _ _ H)).
Qed.
Lemma raised_name {n} G menu a h (v:@derives n G(Bank.name menu a h)):
 derives(map(frename fsucc)G)(Bank.name menu(sh a)(sh h)).
Proof. apply conjunction_intro.
 - pose(d:=Moves.proof _ _ (conjunction_left _ _ _ _ v) _ fsucc _ (fun F H=>in_map _ _ _ H)).
   rewrite <-(GenRule.Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j)))),Gate.name_sub in d.
   now rewrite !(GenRule.Rule.variable_terms fsucc _ (fun _=>eq_refl)) in d.
 - rewrite <-Bank.range_ren;exact(Moves.proof _ _ (conjunction_right _ _ _ _ v) _ fsucc _ (fun F H=>in_map _ _ _ H)).
Qed.
Definition extended {n}(e:nat->term n)f:=up(up e f)(S f).
Lemma earlier {n}(e:nat->term n)f i (small:i<f):extended e f i=sh(sh(e i)).
Proof. unfold extended,up,set;rewrite(proj2(Nat.eqb_neq i (S f)) ltac:(lia)),(proj2(Nat.eqb_neq i f) ltac:(lia));reflexivity. Qed.
Lemma extended_below r f (old:below r f):below(L.push(f,S f)r)(S(S f)).
Proof. intros [|i];cbn;[lia|destruct(old i);lia]. Qed.
Lemma carried {n} G menu e r f (small:below r f)(old:@named n G menu e r):
 named(map(frename fsucc)(map(frename fsucc)G))menu(extended e f)r.
Proof. intro i;rewrite !earlier by apply(small i);apply raised_name,raised_name,old. Qed.

Lemma value_ext r u (eq:forall j,r j=u j)t:L.value r t=L.value u t.
Proof. induction t as [j|j|[|j] t ih|j t ih s ihs];cbn;congruence. Qed.
Lemma translate_ext p:forall f r u,(forall j,r j=u j)->L.translate f r p=L.translate f u p.
Proof. induction p as [a b|j a|[|j] a b|j a b c|p hp q hq|p hp|p hp];intros f r u eq;cbn;
 try reflexivity;try now rewrite !(value_ext r u eq).
 - f_equal;[apply hp|apply hq];exact eq.
 - unfold L.notp;f_equal;apply hp,eq.
 - f_equal;f_equal;f_equal;apply hp;intros [|j];[reflexivity|exact(eq j)].
Qed.
Definition reading {n} menu (e:nat->term n) f r p:=
 Sentences.read_named menu e(L.translate f(regs r)(formula_of p)).
Theorem transfer p:forall {n} G src dst (e:nat->term n) f r,below r f->
 named G src e r->named G dst e r->derives G(reading src e f r p)->derives G(reading dst e f r p).
Proof.
 induction p as [a b|a b|p hp q hq|p hp|a p ih];intros n G src dst e f r small old new d.
 - unfold reading in *;cbn [formula_of L.translate]in *;rewrite !literal in *;exact d.
 - unfold reading in *;cbn [formula_of Theories.mem L.translate]in *;rewrite !literal in *;exact d.
 - apply implication_intro;apply(hq _ _ src dst e f r small (weaken_named _ _ _ _ old _)(weaken_named _ _ _ _ new _)).
   eapply implication_elim;[apply under;exact d|apply(hp _ _ dst src e f r small (weaken_named _ _ _ _ new _)(weaken_named _ _ _ _ old _)),here_rule].
 - apply implication_intro;eapply implication_elim;[apply under;exact d|].
   apply(hp _ _ dst src e f r small (weaken_named _ _ _ _ new _)(weaken_named _ _ _ _ old _)),here_rule.
 - unfold reading in d|-*;cbn [formula_of L.translate Theories.mem]in d|-*.
   set(r':=L.push(f,S f)r).
   assert(agree:forall j,L.push(V f,V(S f))(regs r)j=regs r' j)by(intros [|j];reflexivity).
   rewrite (value_ext _ _ agree (term_of(shift a))), (translate_ext (formula_of p) _ _ _ agree) in d|-*.
   rewrite !literal in d|-*; unfold r' at 1 in d; try rewrite under_point in d;
   change (point r' (shift a)) with (point(L.push(f,S f)r)(shift a)) in *;rewrite ?under_point in d|-*.
   apply universal_intro,universal_intro,implication_intro,implication_intro.
   pose(u:=extended e f).
   match goal with |-derives (?M::?N::?J)_=>pose(D:=M::N::J);pose(edge:=here_rule (N::J) M);pose(born:=under _ _ M(here_rule J N))end.
   pose(parent:=at_point _ _ _ _ a (carried _ _ _ _ _ small old)).
   assert(w:derives D(Bank.name src(u f)(u(S f)))).
   { apply conjunction_intro;[exact(conjunction_left _ _ _ _ born)|].
     eapply Bank.inherit;[apply under,under;exact(conjunction_right _ _ _ _ parent)|
     exact(conjunction_left _ _ _ _ (conjunction_left _ _ _ _ edge))]. }
   assert(stays:forall menu, named G menu e r->derives D(Bank.name menu(u f)(u(S f)))->
       named D menu u r').
   { intros menu h head [|i];[exact head|apply under,under;exact(carried _ _ _ _ _ small h i)]. }
   apply(ih _ D src dst u (S(S f)) r' (extended_below r f small) (stays src old w)(stays dst new born)).
   pose(rule:=fresh_body _ _ (fresh_body _ _ d)).
   exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ (under _ _ _ (under _ _ _ rule)) w) edge).
Qed.
Print Assumptions transfer.
