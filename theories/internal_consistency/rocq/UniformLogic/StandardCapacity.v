(** Recover the tower value from arbitrary R witnesses of the two tables.
    Only the external index of this theorem is standard. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language Certificates GroundLogic Selector StandardLevel Standard.
From UniformLogic Require CarrierTest.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation tower := FiniteCodes.tower.
Local Abbreviation edge := CarrierTest.edge.
Local Abbreviation rel := CarrierTest.relation.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).

Lemma shift_comm {n m} (f:Fin n->Fin m)(t:term n):
 trename (weak f)(trename fsucc t)=trename fsucc(trename f t).
Proof. induction t;cbn;congruence. Qed.
Lemma tm_ren {n m}(f:Fin n->Fin m)e u a
 (env:forall i,trename f(e i)=u i):trename f(tm e a)=tm u a.
Proof. induction a;cbn;auto using rename_numeral;congruence. Qed.
Lemma fm_ren {n m}(f:Fin n->Fin m)e u a
 (env:forall i,trename f(e i)=u i):frename f(fm e a)=fm u a.
Proof.
 revert n m f e u env;induction a;intros;cbn;f_equal;auto using tm_ren.
 all:apply IHa;intro j;unfold up,set;destruct(j=?i);[reflexivity|now rewrite shift_comm,env].
Qed.
Definition raised {n}(e:nat->term n)i:=trename fsucc(e i).
Lemma weaken_fm {n}(e:nat->term n)a:frename fsucc(fm e a)=fm(raised e)a.
Proof. apply fm_ren;reflexivity. Qed.

(** Prefix comparisons below a standard numeral 'i' can be carried to
    any endpoint that covers 'i', without transitivity for arbitrary R terms. *)
Lemma prefix {n} G (z:term n) i j (small:j<=i)(large:derives G(less_equal(numeral i)z)):
 derives G(less_equal(numeral j)z).
Proof.
 eapply disjunction_elim;[exact(compare_at G z j)| |apply here_rule].
 apply(bound_cases _ j z);[apply here_rule|]. intros h hj.
 pose(eq:=here_rule (less_equal z(numeral j)::G)(equal z(numeral h))).
 pose(old:=under _ _ (equal z(numeral h)) (under _ _ (less_equal z(numeral j)) large)).
 pose(ih:=replace_name _ (@empty n) 0 (Le(N i)(V 0)) z (numeral h) eq old).
 destruct(Nat.le_gt_cases i h)as [ok|bad].
 - exact(replace_name _ (@empty n) 0 (Le(N j)(V 0)) (numeral h) z (eq_sym_rule _ _ _ eq)
    (numeral_order _ j h ltac:(lia))).
 - apply source_ex_falso;exact(mp(above_bound _ i h bad)ih).
Qed.
Lemma proper {n} G (z:term n) i (fit:derives G(less_equal(numeral(S i))z)):
 derives G(neg(equal(numeral i)z)).
Proof.
 apply implication_intro;pose(eq:=eq_sym_rule _ _ _ (here_rule G(equal(numeral i)z))).
 exact(mp(above_bound _ (S i)i ltac:(lia))
    (replace_name _ (@empty n) 0 (Le(N(S i))(V 0)) z (numeral i) eq (under _ _ _ fit))).
Qed.

(** Carry the old premises through the two witness binders using a
    single implication. Neither witness needs to be a numeral. *)
Lemma two_fresh {n} G (K Q:formula n) (P:formula(S n))(B:formula(S(S n)))
 (h:derives G(existential(conjunction P(existential B))))(k:derives G K)
 (use:forall D,derives D(frename fsucc(frename fsucc K))->derives D(frename fsucc P)->
  derives D B -> derives D(frename fsucc(frename fsucc Q))):derives G Q.
Proof.
 eapply implication_elim;[|exact k]. eapply existential_elim;[exact h|].
 pose(C:=map(frename fsucc)G). pose(one:=here_rule C(conjunction P(existential B))).
 eapply existential_elim;[exact(rhs one)|]. apply implication_intro.
 apply use;[apply here_rule| |apply under,here_rule].
 apply under,under. exact(lhs(here_rule (map(frename fsucc)C)(frename fsucc(conjunction P(existential B))))).
Qed.
Definition stop (p:bool):=if p then V 9 else V 0.
Definition update (p:bool):=if p then (fun a b=>Eq b(Plus a a)) else rank_power.
Definition setup := Both checked (Le(N 1)(V 1)).
Definition state (p:bool) i := Both setup (Both (Le(N i)(V 1)) (Both(Le(V 20)(V 1))
 (Both(Le(N i)(stop p)) (rel p (N i)(V 20))))).
Definition answer j := Eq(V 20)(N j).
Definition reads p i j := forall n (e:nat->term n) G, derives G(fm e(state p i))-> derives G(fm e(answer j)).
Definition current {n}(e:nat->term n)(p:bool):=if p then e 9 else e 0.
Definition edge_at {n}(e:nat->term n)(p:bool)i x:=
 edge (if p then e 2 else e 4)(if p then e 3 else e 5)i x.
Lemma row_at {n}(e:nat->term n)p i : fm e(rel p (N i)(V 20)) = edge_at e p (numeral i)(e 20).
Proof.
 destruct p;unfold edge_at,CarrierTest.edge,CarrierTest.row_base,CarrierTest.relation,power,rank,row,witness,factor,index;
 cbn [fm tm up set fin_match];unfold up,set;cbn;rewrite !rename_numeral;reflexivity.
Qed.
Lemma use_row p i j (reader:reads p i j) {n} G (e:nat->term n) y
 (world:derives G(fm e setup))(fi:derives G(less_equal(numeral i)(e 1)))
 (fy:derives G(less_equal y(e 1)))(top:derives G(less_equal(numeral i)(current e p)))
 (value:derives G(edge_at e p(numeral i)y)):derives G(equal y(numeral j)).
Proof.
 apply(reader n (set e 20 y) G); repeat first [apply conjunction_intro; [exact world|]|
  apply conjunction_intro;[exact fi|]|apply conjunction_intro;[exact fy|]].
 apply conjunction_intro;[destruct p;exact top|rewrite row_at;destruct p;exact value].
Qed.
Lemma unique {n} G (e:nat->term n) p i x y (world:derives G(fm e setup))
 (fi:derives G(less_equal i(e 1)))(fx:derives G(less_equal x(e 1)))(fy:derives G(less_equal y(e 1)))
 (A:derives G(edge_at e p i x))(B:derives G(edge_at e p i y)):derives G(equal x y).
Proof.
 apply(CarrierTest.single G e p i x y);try assumption.
 destruct p;[exact(lhs(lhs world))|exact(lhs(rhs(lhs world)))].
Qed.
Definition body p:=Both(rel p(V 6)(V 7))(Both(rel p(Next(V 6))(V 8))(update p(V 7)(V 8))).
Definition effect {n}(e:nat->term n)(p:bool)(x y:term n):=
 if p then equal y(addition x x) else
 conjunction(less_equal x(e 9))(conjunction(less_equal y(e 9))(edge_at e true x y)).
Lemma request {n} G (e:nat->term n) p j (world:derives G(fm e setup))
 (fit:derives G(less_equal(numeral(S j))(current e p))):
 derives G(fm(set e 6(numeral j))(witness 7(V 1)(witness 8(V 1)(body p)))).
Proof.
 pose(reply:=witness 7(V 1)(witness 8(V 1)(body p))).
 pose(test:=Arr(Le(V 6)(stop p))(Arr(Not(Eq(V 6)(stop p)))reply)).
 assert(inc:derives G(fm e(All 6 test)))by
 (destruct p;[exact(lhs(rhs(rhs(rhs(rhs(rhs(rhs(lhs world))))))))|
 exact(rhs(rhs(rhs(rhs(rhs(rhs(rhs(lhs world))))))))]).
 pose(call:=all_read G e 6 test(numeral j)inc).
 pose(low:=prefix G (current e p) (S j) j ltac:(lia) fit). pose(ne:=proper _ _ _ fit).
 destruct p;exact(mp(mp call low)ne).
Qed.

Lemma step p j expected
 (use:forall n (e:nat->term n) G x y,
   derives G(fm e(state p(S j))) -> derives G(less_equal x(e 1)) -> derives G(less_equal y(e 1)) ->
   derives G(edge_at e p(numeral j)x) -> derives G(edge_at e p(numeral(S j))y) ->
   derives G(effect e p x y) -> derives G(equal(e 20)(numeral expected))):
 reads p (S j) expected.
Proof.
 intros n e G data.
 assert(top:derives G(less_equal(numeral(S j))(current e p)))by(destruct p;exact(lhs(rhs(rhs(rhs data))))).
 pose(h:=request G e p j(lhs data) top).
 eapply(two_fresh G (fm e(state p(S j)))(fm e(answer expected)) _ _ h data).
 intros D packed X witnesses;rewrite !weaken_fm in packed|-*.
 pose(e':=raised(raised e)).
 pose(x:=@variable (S(S n)) (fsucc fzero));pose(y:=@variable (S(S n)) fzero).
 pose(i:=trename fsucc(trename fsucc(@numeral n j))).
 assert(index:i=numeral j)by(unfold i;now rewrite !rename_numeral).
 assert(left:derives D(edge_at e' p i x))by(destruct p;exact(lhs(rhs witnesses))).
 assert(right:derives D(edge_at e' p (successor i)y))by(destruct p;exact(lhs(rhs(rhs witnesses)))).
 rewrite index in left,right.
 apply(use _ e' D x y packed);[exact X|exact(lhs witnesses)|exact left|exact right|].
 destruct p;exact(rhs(rhs(rhs witnesses))).
Qed.
Record ports {n} G (e:nat->term n) p i := Ports {
 world:derives G(fm e setup); fi:derives G(less_equal(numeral i)(e 1));
 fy:derives G(less_equal(e 20)(e 1)); top:derives G(less_equal(numeral i)(current e p));
 row:derives G(edge_at e p(numeral i)(e 20))
}.
Lemma fields {n} G (e:nat->term n) p i (d:derives G(fm e(state p i))):ports G e p i.
Proof.
 constructor;[exact(lhs d)|exact(lhs(rhs d))|exact(lhs(rhs(rhs d)))|
 destruct p;exact(lhs(rhs(rhs(rhs d))))|rewrite <-row_at;exact(rhs(rhs(rhs(rhs d))))].
Qed.
Definition eq_chain {n} G (x y z:term n)(a:derives G(equal x y))(b:derives G(equal y z)):
 derives G(equal x z):=replace_name G(set empty 1 x)0(Eq(V 1)(V 0))y z b a.
Definition move_bound {n} G (x y z:term n)(eq:derives G(equal x y))(fit:derives G(less_equal x z)):
 derives G(less_equal y z):=replace_name G(set empty 1 z)0(Le(V 0)(V 1))x y eq fit.

Theorem powers i:reads true i (2^i).
Proof.
 induction i as [|i ih].
 - intros n e G data;destruct(fields _ _ _ _ data)as [s f b t val0].
   exact(unique G e true zero (e 20)(numeral 1)s f b(rhs s)val0(lhs(rhs(rhs(lhs s))))).
 - apply step. intros n e G x y data bx bound_y left right doubled.
   destruct(fields _ _ _ _ data)as [s fi fy top row].
   pose(ix:=prefix G (e 1)(S i)i ltac:(lia)fi).
   pose(it:=prefix G (e 9)(S i)i ltac:(lia)top).
   pose(named:=use_row true i (2^i) ih G e x s ix bx it left).
   pose(same:=unique G e true (numeral(S i))(e 20)y s fi fy bound_y row right).
   pose(sum:=args G x x (numeral(2^i))(numeral(2^i))(numeral(2^i+2^i))
     addition Plus (fun _=>eq_refl) named named(theory _ _ _ (ax_add _ _))).
   replace (2^S i) with (2^i+2^i) by (rewrite Nat.pow_succ_r';lia).
   exact(eq_chain G _ _ _ same (eq_chain G _ _ _ doubled sum)).
Qed.
Theorem ranks i:reads false i (tower i).
Proof.
 induction i as [|i ih].
 - intros n e G data;destruct(fields _ _ _ _ data)as [s f b t val0].
   exact(unique G e false zero (e 20)zero s f b f val0(lhs(rhs(rhs(rhs(lhs s)))))).
 - apply step. intros n e G x y data bx bound_y left right action.
   destruct(fields _ _ _ _ data)as [s fi fy top row].
   pose(ix:=prefix G (e 1)(S i)i ltac:(lia)fi).
   pose(it:=prefix G (e 0)(S i)i ltac:(lia)top).
   pose(named:=use_row false i (tower i) ih G e x s ix bx it left).
   pose(same:=unique G e false (numeral(S i))(e 20)y s fi fy bound_y row right).
   pose(argument:=CarrierTest.index_move G(e 2)(e 3)x(numeral(tower i))y named(rhs(rhs action))).
   pose(size:=use_row true (tower i) (2^tower i)(powers(tower i)) G e y s
     (move_bound G _ _ _ named bx) bound_y (move_bound G _ _ _ named (lhs action))argument).
   exact(eq_chain G _ _ _ same size).
Qed.
Print Assumptions powers.
Print Assumptions ranks.

Lemma last_row {n} G (e:nat->term n) k (height:e 0=numeral k)
 (checked0:derives G(fm e checked))(fit:derives G(less_equal(e 9)(e 1)))
 (fk:derives G(less_equal(numeral k)(e 1)))(one:derives G(less_equal(numeral 1)(e 1)))
 (self:derives G(less_equal(e 1)(e 1))):derives G(equal(e 1)(numeral(tower(S k)))).
Proof.
 pose(s:=conjunction_intro _ _ _ _ checked0 one).
 pose proof (lhs(rhs(rhs(rhs(rhs checked0))))) as rk.
 change(derives G(edge_at e false (e 0)(e 9)))in rk;rewrite height in rk.
 assert(kbound:derives G(less_equal(numeral k)(current e false)))by(unfold current;rewrite height;apply numeral_order;lia).
 pose(last:=use_row false k(tower k)(ranks k) G e(e 9)s fk fit kbound rk).
 pose(power_last:=lhs(rhs(rhs(rhs(rhs(rhs checked0)))))).
 pose(value:=CarrierTest.index_move G(e 2)(e 3)(e 9)(numeral(tower k))(e 1) last power_last).
 pose(t:=numeral_order G(tower k)(tower k) ltac:(lia)).
 pose(last_bound:=replace_name G (@empty n)0(Le(N(tower k))(V 0))(numeral(tower k))(e 9)(eq_sym_rule _ _ _ last)t).
 exact(use_row true (tower k)(tower(S k))(powers(tower k)) G e(e 1)s
   (move_bound G _ _ _ last fit)self last_bound value).
Qed.
Definition finish {n} k (z:term n):=
 implication(less_equal(numeral k)z)(implication(less_equal(numeral 1)z)
 (implication(less_equal z z)(equal z(numeral(tower(S k)))))).
Lemma finish_ren {n} k (z:term n):frename fsucc(finish k z)=finish k(trename fsucc z).
Proof. unfold finish;cbn[frename];rewrite !rename_numeral;reflexivity. Qed.
Lemma body_finish {n} G (e:nat->term n) k (height:e 0=numeral k)
 (c:derives G(fm e checked))(fit:derives G(less_equal(e 9)(e 1))):derives G(finish k(e 1)).
Proof.
 apply implication_intro,implication_intro,implication_intro. eapply(last_row _ e k height).
 - apply under,under,under;exact c.
 - apply under,under,under;exact fit.
 - apply under,under,here_rule.
 - apply under,here_rule.
 - apply here_rule.
Qed.
Lemma take_table {n} G (e:nat->term n) i A k z (some:derives G(fm e(Ex i A)))
 (use:forall D,derives D(fm(up e i)A)->derives D(finish k(trename fsucc z))):
 derives G(finish k z).
Proof. eapply existential_elim;[exact some|]. rewrite finish_ren;apply use,here_rule. Qed.
Lemma from_tables {n} G k (z:term n) (h:derives G(fm(set(valuation(numeral k))1 z)tables)):
 derives G(finish k z).
Proof.
 unfold tables,witness in h.
 eapply (take_table _ _ _ _ _ _ h);intros D table.
 do 4 (eapply (take_table _ _ _ _ _ _ table);clear table;let ctx:=fresh "ctx" in intros ctx table).
 match type of table with derives ?ctx (fm ?e _) =>
   eapply(body_finish ctx e k);[|exact(rhs table)|exact(lhs table)] end.
 unfold up,valuation,set;cbn;now rewrite !rename_numeral.
Qed.

Theorem from_level {n} G k (z:term n)(h:derives G(level(numeral k)z)):
 derives G(equal z(numeral(tower(S k)))).
Proof.
 pose(c:=lhs h). exact(mp(mp(mp(from_tables G k z(rhs h))(lhs c))(lhs(rhs c)))(lhs(rhs(rhs c)))).
Qed.
Theorem value {n} G k (z:term n):
 derives G(implication(level(numeral k)z)(equal z(numeral(tower(S k))))).
Proof. apply implication_intro,from_level,here_rule. Qed.
Theorem exact_level k : @derives 0 [] (universal(FunctionalSyntax.iff
 (level(numeral k)(variable fzero))(equal(variable fzero)(numeral(tower(S k)))))).
Proof.
 apply universal_intro,conjunction_intro;[apply value|apply implication_intro].
 eapply(replace_name _ (valuation(numeral k))1 level_template (numeral(tower(S k))) (variable fzero)).
 - apply eq_sym_rule,here_rule.
 - exact(StandardLevel.standard _ _ k).
Qed.
Print Assumptions from_level.
Print Assumptions value.
Print Assumptions exact_level.
