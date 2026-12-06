(** Price both witnesses at a fixed number of exponentiations above the
    actual source carrier. Word limits are ordinary radix powers. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Setoid Lia.
From Pi1Limits Require Export FiniteCostPackDiagram.
From Pi1Limits Require FiniteCostRows FiniteCostDiagram.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Fixpoint up {M}(h:nat)(D:@expr M):=match h with O=>D|S j=>power(up j D) end.
Fixpoint words {M}(slots:nat)(D:@expr M):=match slots with O=>1|S j=>D*words j D end.
Definition overhead slots xs:=(21+Nat.max (FiniteCostDiagram.highest xs) (1+3*slots))%nat.

Section Estimate.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Local Abbreviation E:=(@expr M).
Local Abbreviation chain:=(trans classic hm).
Lemma step (x:E):x<=power x.
Proof. exact(chain _ _ _ (next_ge classic hm x)(exp_index classic hm x)). Qed.
Lemma pad h k (D:E)(small:(h<=k)%nat):up h D<=up k D.
Proof. induction small;[apply refl;assumption|exact(chain _ _ _ IHsmall(step _))]. Qed.
Lemma doubled (x:E):power(unary 0%nat x)==power x+power x.
Proof. transfer hm [x];apply ent_exp_successor;assumption. Qed.
Lemma sum x y (D:E) (sx:x<=D)(sy:y<=D):x+y<=up 2 D.
Proof.
 pose proof(step D)as t.
 eapply chain;[apply(add_mono classic hm);exact(chain _ _ _ sx t)||exact(chain _ _ _ sy t)|].
 setoid_rewrite <-(doubled D);apply exp_mon;try assumption;apply exp_index;assumption.
Qed.
Lemma product x y (D:E)(sx:x<=D)(sy:y<=D):x*y<=up 3 D.
Proof.
 eapply chain with(b:=power D*power D);[apply(mul_mono classic hm);[exact(chain _ _ _ sx(step D))|exact(chain _ _ _ sy(step D))]|].
 setoid_rewrite <-(exp_add classic hm D D);apply exp_mon;try assumption;apply sum;apply refl;assumption.
Qed.
Lemma add_height i j (x y D:E)(sx:x<=up i D)(sy:y<=up j D):
 x+y<=up (2+Nat.max i j) D.
Proof. apply sum;[exact(chain _ _ _ sx(pad _ _ D(Nat.le_max_l i j)))|exact(chain _ _ _ sy(pad _ _ D(Nat.le_max_r i j)))]. Qed.
Lemma mul_height i j (x y D:E)(sx:x<=up i D)(sy:y<=up j D):
 x*y<=up (3+Nat.max i j) D.
Proof. apply product;[exact(chain _ _ _ sx(pad _ _ D(Nat.le_max_l i j)))|exact(chain _ _ _ sy(pad _ _ D(Nat.le_max_r i j)))]. Qed.
Lemma one_paid (D:E):1<=up 1 D.
Proof. apply exp_positive;assumption. Qed.
Lemma word_paid slots (D:E):words slots D<=up (1+3*slots) D.
Proof.
 induction slots as [|i ih];[apply one_paid|].
 replace (1+3*S i)%nat with (3+Nat.max 0 (1+3*i))%nat by lia.
 exact(mul_height 0 _ D _ D (refl classic hm D) ih).
Qed.
Lemma syntax_paid i (D:E):number i<=up i D.
Proof. induction i;[apply zero_le;assumption|].
 eapply chain;[apply exp_index;assumption|apply exp_mon;assumption].
Qed.
Lemma addr_paid (i w D:E)(si:i<=D)(sw:w<=D):address i w<=up 7 D.
Proof.
 pose proof(sum i w D si sw)as add.
 exact(add_height 5 0 _ _ D (mul_height 2 2 _ _ D add add)si).
Qed.
Lemma fees (B:E):period_bound B<=up 4 B /\ payload_bound B<=up 14 B.
Proof.
 assert(sq:period_bound B<=up 4 B)by(apply exp_mon;try assumption;apply product;apply refl;assumption).
 split;[exact sq|].
 assert(next:B+1<=up 3 B)by(exact(add_height 0 1 B 1 B(refl classic hm B)(one_paid B))).
 assert(fit:factor(period_bound B)B<=up 9 B)by
  (exact(add_height 7 1 _ _ B(mul_height 3 4 _ _ B next sq)(one_paid B))).
 unfold payload_bound;apply(chain _ (up 13 B));[apply exp_mon;try assumption;exact(mul_height 3 9 _ _ B next fit)|].
 apply pad;lia.
Qed.
Lemma up_mon h (x y:E):x<=y -> up h x<=up h y.
Proof. intro ok;induction h;[exact ok|apply exp_mon;assumption]. Qed.
Lemma up_add i j (D:E):up i(up j D)=up(i+j)D.
Proof. induction i;[reflexivity|cbn;now rewrite IHi]. Qed.
Theorem priced slots xs (D L:E)(word:L<=words slots D):
 let B:=address(number(FiniteCostDiagram.highest xs))L in
 period_bound B<=up(overhead slots xs)D /\ payload_bound B<=up(overhead slots xs)D.
Proof.
 intro B;set(h:=Nat.max(FiniteCostDiagram.highest xs)(1+3*slots)).
 assert(ib:number(FiniteCostDiagram.highest xs)<=up h D)by
   (eapply chain;[apply syntax_paid|apply pad,Nat.le_max_l]).
 assert(wb:L<=up h D)by(exact(chain _ _ _ word(chain _ _ _ (word_paid slots D)(pad _ _ D(Nat.le_max_r _ _))))).
 pose proof(addr_paid _ _ _ ib wb)as bound;fold B in bound.
 rewrite up_add in bound;destruct(fees B)as [p q].
 unfold overhead;fold h;split.
 - eapply chain;[exact p|];eapply chain;[exact(up_mon 4 _ _ bound)|];rewrite up_add;apply pad;lia.
 - eapply chain;[exact q|];eapply chain;[exact(up_mon 14 _ _ bound)|];rewrite up_add;apply pad;lia.
Qed.
End Estimate.
Print Assumptions priced.

From Hw Require Import EANativeOrder EANativeFieldSemantics EANativeTowerSemantics EAAckermannModelCarrier EAAckermannModel HRelationalSemantics EARelationalModelLaws EAAckermannNumerals EAPredicateCut
  SumRelationalSemantics HFiniteMarginSemantics FullNATInterpretation EASumSemantics
  EAPredicateFinitePrefix EAInterpretation SuperexponentialCut.
From Pi1Limits Require DiagramReplay FiniteCostEA.
From FiniteReflection Require Reading Inference.
From ModelTruth Require Assignment.
From CutTransfer Require Prefix.

(** Pay every free digit at an atom and every pushed digit on the way to it. *)
Fixpoint formula_slots d p:=match p with
 | All q=>formula_slots(S d)q | Not q=>formula_slots d q
 | Imp a b=>Nat.max(formula_slots d a)(formula_slots d b)
 | a=>Nat.max d(Assignment.slots a) end.
Fixpoint guard_slots d g:=match g with
 | Reading.leaf p=>formula_slots d p
 | Reading.bind h=>guard_slots(S d)h
 | Reading.fork a b=>Nat.max(guard_slots d a)(guard_slots d b) end.
Definition slots_of g p:=Nat.max(guard_slots O g)(formula_slots O p).

Lemma atom_language p (wf:formula_wf TH p=true):
 Forall(fun a=>formula_wf TH a=true)(DiagramReplay.atoms p).
Proof.
 induction p;cbn [DiagramReplay.atoms];try solve[constructor;[exact wf|constructor]].
 - apply Forall_app;split;[apply IHp1|apply IHp2];apply andb_true_iff in wf;tauto.
 - apply IHp,wf.
 - apply IHp,wf.
Qed.
Lemma guard_language g (auth:Inference.genuine g):
 Forall(fun a=>formula_wf TH a=true)(DiagramReplay.guard_atoms g).
Proof.
 induction g;cbn [DiagramReplay.guard_atoms].
 - apply atom_language,(FiniteCostEA.genuine_language (Reading.leaf a)),auth.
 - apply Forall_app;split;[apply IHg1|apply IHg2];apply auth.
 - apply IHg,auth.
Qed.

Section Read.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Variables c D n:er_carrier M.
Variable z:eah_carrier M D.
Definition represented slots xs width L per data:=
 forall word,er_order M word L -> exists tau,
 valuation D width slots word tau /\
 forall p,In p xs -> forall i,eval(id p)i ->
 (physical_entry per data i word <-> er_formula_denote (eah_structure M c D n D D z)tau p).

Theorem at_head l (sn:er_successor M l n)(hz:er_zero M(eah_value M D z))
 (head:ean_field M c D(eah_value M D z)D)(trace:ent_tower_trace M c D n D)
 slots xs (lang:Forall(fun p=>formula_wf TH p=true)xs):
 exists width L per data,er_exponent M width D /\ eval(words slots(lit D))L /\
  1<=lit per /\ lit per<=up(overhead slots xs)(lit D) /\ lit data<=up(overhead slots xs)(lit D) /\
  represented slots xs width L per data.
Proof.
 destruct(FiniteCostRows.radix_from_head M classic hm c D n l _ sn hz head trace)as [width radix].
 destruct(total hm (words slots(lit D)))as [L lv].
 destruct(from_rows classic hm c D n width L z slots xs lang)as [per [data [pc [dc [pos read]]]]].
 assert(wl:lit L<=words slots(lit D)).
 { exists L,L;split;[apply er_eq_refl,er_model_algebra,hm|split;[exact lv|apply ean_order_reflexive;assumption]]. }
 destruct(priced classic hm slots xs (lit D)(lit L)wl)as [pb db].
 exists width,L,per,data;split;[exact radix|split;[exact lv|split;[exact pos|split;
    [exact(trans classic hm _ _ _ pc pb)|split;[exact(trans classic hm _ _ _ dc db)|]]]]].
 intros word fit;destruct(FiniteCostRows.valuation M classic hm D width z slots word radix hz)as [tau vt].
 exists tau;split;[exact vt|intros p inside i iv;exact(read p inside i word tau iv fit vt)].
Qed.
End Read.

Theorem stage (classic:h_classical) b p:
 Provable TEA(FiniteCostPackDiagram.sentence (slots_of(Prefix.stage b)p)
    (FiniteCostDiagram.vocabulary(Prefix.stage b)p)).
Proof. apply FiniteCostPackDiagram.universal,classic. Qed.

From Hw Require Import EANativeTower EAAckermannCutModels.
Section Allowance.
Context (M:ea_rel_structure)(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Lemma append_step k:forall x y v,eaa_index_span M k x y -> er_successor M y v ->
 eaa_index_span M (S k) x v.
Proof.
 induction k;intros x y v span edge.
 - exists v;split;[apply(proj2(er_unary_proper M A 0 x y v v span(er_eq_refl M A v))),edge|apply er_eq_refl,A].
 - destruct span as [u [first rest]];exists u;split;[exact first|exact(IHk _ _ _ rest edge)].
Qed.
Theorem allowance h x k n D (span:eaa_index_span M k x n)(tower:ent_bounded_tower M n D):
 exists height cap,eaa_index_span M (h+k) x height /\ ent_bounded_tower M height cap /\ eval(up h(lit D))cap.
Proof.
 induction h.
 - exists n,D;split;[exact span|split;[exact tower|apply er_eq_refl,A]].
 - destruct IHh as(j & v & dist & trace & value).
   destruct(er_unary_total M A 0 j)as [sj s],(er_unary_total M A 1 v)as [ev ex].
   exists sj,ev;split;[exact(append_step _ _ _ _ dist s)|split;[exact(ent_bounded_tower_successor M classic hm j sj v ev s ex trace)|]].
   exists v;auto.
Qed.
End Allowance.

Theorem from_tuple M (classic:h_classical)(hm:er_model M) margin arity q
 (bd:bounded q)(wf:formula_wf TPred q=true)(sc:scoped arity q=true)
 (cls:closed(hfm_prefix arity q)=true) x (inside:eas_domain M superexp_cut_template x)
 parameters (below:forall i,(i<arity)%nat->er_order M(parameters i)x)
 (bad:~sum_rel_denote M (eas_domain M superexp_cut_template) parameters q) b:
 let g:=Prefix.stage b in let p:=full_nat_translation margin(hfm_prefix arity q) in
 let s:=slots_of g p in let xs:=FiniteCostDiagram.vocabulary g p in
 exists l n D c (z:eah_carrier M D) width L per data,
 eaa_index_span M margin x l /\ er_successor M l n /\ er_zero M(eah_value M D z) /\
 ean_field M c D(eah_value M D z)D /\ ent_tower_trace M c D n D /\
 ~er_formula_denote (eah_structure M c D n D D z)(fun _=>z)p /\
 er_exponent M width D /\ eval(words s(lit D))L /\ 1<=lit per /\
 lit per<=up(overhead s xs)(lit D) /\ lit data<=up(overhead s xs)(lit D) /\
 represented c D n z s xs width L per data /\
 exists height cap, eaa_index_span M (overhead s xs + S margin) x height /\
 eas_domain M superexp_cut_template height /\ ent_bounded_tower M height cap /\
 er_order M per cap /\ er_order M data cap.
Proof.
 intros g p s xs.
 destruct(FiniteCostEA.from_tuple M classic hm margin arity q bd wf sc cls x inside parameters below bad)
   as(l & n & D & c & z & span & sn & hz & head & trace & fail).
 assert(lang:Forall(fun a=>formula_wf TH a=true)xs).
 { unfold xs,FiniteCostDiagram.vocabulary;apply Forall_app;split.
   - apply guard_language,Prefix.genuine.
   - apply atom_language,full_nat_translation_language;revert wf;generalize arity;intros j;induction j;cbn;auto. }
 destruct(at_head classic hm c D n z l sn hz head trace s xs lang)as(w & L & per & data & radix & len & pos & cp & dp & read).
 pose proof(append_step M hm margin x l n span sn)as dist.
 destruct(allowance M classic hm (overhead s xs) x (S margin)n D dist
   ltac:(exists c;split;[exact trace|exists(eah_value M D z);auto]))as(height & cap & gap & tower & value).
 assert(room:forall a,lit a<=up(overhead s xs)(lit D) -> er_order M a cap).
 { intros a paid;exact(proj1(orders hm (lit a) _ a cap (er_eq_refl M (er_model_algebra M hm)a)value)paid). }
 assert(funded:eas_domain M superexp_cut_template height)by
  (apply(proj2(eacm_cut_native M classic hm height));exists cap;exact tower).
 exists l,n,D,c,z,w,L,per,data;split;[exact span|split;[exact sn|split;[exact hz|split;[exact head|
 split;[exact trace|split;[exact fail|]]]]]].
 split;[exact radix|split;[exact len|split;[exact pos|split;[exact cp|split;[exact dp|split;[exact read|]]]]]].
 exists height,cap;auto 8.
Qed.
Print Assumptions at_head.
Print Assumptions stage.
Print Assumptions from_tuple.
