(** Pay the larger source oracle out of the first half of the same physical
    window. The ten deletion services use its second half. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality
 ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentBounds
 ArithmeticSourceWindowBudget ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax
 ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticBoundedDigitSubstitution ArithmeticDomainSyntax ArithmeticExponentLaws ArithmeticAdditionOrder.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room Supply.
From ManuscriptOperandWeakening Require Result.
From ManuscriptCompactHit Require Children Prepared Reserve.
From ManuscriptDeletionAllocation Require Tables Schedule Endpoint.
From ManuscriptReachSetup Require Source.
From ManuscriptReachPrice Require Geometry.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation le G x y:=(derives G(Le x y)).
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Record prices G (p:env) B : Type := {
 six_width:p 0=B;
 raw_width:p 3=Source.wide(p 0);
 label_width:p 18=B;
 six_fits:le G(p 0)(p 30);
 raw_fits:le G(p 3)(p 30);
 six_table:le G(p 1)(p 30);
 raw_table:le G(p 2)(p 30);
 label_table:le G(p 19)(p 30);
 geometry:derives G(Geometry.frame p)
}.
Lemma oracle_room G p B (paid:prices G p B):le G(it 112(p 0))(p 3).
Proof. rewrite (raw_width _ _ _ paid);apply reflexive. Qed.
(** Both numerical inputs of the persistent operand donor, at the same digit. *)
Lemma donor_prices G p v (paid:prices G p(Children.width v)):
 (derives G(Eq(p 0)(Children.width v))*le G(it 3 v)(p 30))%type.
Proof.
 split;[rewrite (six_width _ _ _ paid);apply eq_reflexivity|].
 eapply transitive;[|exact(six_fits _ _ _ paid)].
 rewrite(six_width _ _ _ paid);apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Lemma first_bill G v:le G(Supply.price(Source.wide(Children.width v)))(it 2048 v).
Proof.
 pose(q:=Source.wide(Children.width v)).
 pose proof(ArithmeticTermTowerBounds.expression_bound (Supply.price(Var 0)) G (fun _=>q) q
  (fun _=>reflexive _ _))as bill.
 eapply transitive;[exact bill|];unfold q,Source.wide,Children.width.
 rewrite <-!ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone.
 assert(h:ArithmeticTermTowerBounds.height(Supply.price(Var 0))<=16)by(vm_compute;lia);lia.
Qed.
Theorem at_middle G B mid next x Z
 (first:le G(Supply.price(Source.wide B))mid)(last:le G(Tables.bill mid)next)
 (source:derives G(Source.packet B x))
 (use:forall J f,mv G J f->forall p,p 30=rn f mid->prices J p(rn f B)->
  Prepared.bank J p(rn f next)->derives J(Prepared.judgment p(act f x))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(small:=transitive _ _ _ _ (Prepared.width_price G (Source.wide B))first).
 pose(vsmall:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 112 G B)small).
 pose(cost:=transitive _ _ _ _ (ArithmeticIteratedEnvironmentBounds.capacity_monotone G _ _
   (ArithmeticTermTowerBounds.increasing 112 G B))first).
 eapply(Source.open_packet G B x _ source);intros J f m P H K raw_cost six_cost lab_cost raw six lab row.
 pose proof(m _ small)as rw;cbn [rename_formula]in rw;rewrite Source.wide_ren in rw.
 eapply(ManuscriptDeletionAllocation.Endpoint.allocate J(rn f mid)(rn f B)H(Source.wide(rn f B))P(rn f B)K
  _ rw(m _ vsmall)raw six lab).
 intros I g l R a T;cbv zeta;intros paid old fixed fees widths ready.
 pose(p:=Schedule.params (rn g(rn f mid))(rn g(rn f B))(rn g H)(rn g(Source.wide(rn f B)))
  (rn g P)(rn g(rn f B))(rn g K)R a T).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Supply.join _ _ _ _ _ m l)p).
 - apply rename_term_comp.
 - constructor.
   + apply rename_term_comp.
   + apply Source.wide_ren.
   + apply rename_term_comp.
   + exact(l _ (m _ vsmall)).
   + exact(l _ rw).
   + exact(l _ (transitive _ _ _ _ six_cost(m _ cost))).
   + pose proof(m _ first)as b;cbn [rename_formula]in b;rewrite Source.price_ren,Source.wide_ren in b.
     exact(l _ (transitive _ _ _ _ raw_cost b)).
   + exact(l _ (transitive _ _ _ _ lab_cost(m _ cost))).
   + apply Geometry.scheduled;[exact(l _ (m _ vsmall))|].
     change(le I(Source.wide(rn g(rn f B)))(rn g(Source.wide(rn f B))));rewrite Source.wide_ren;apply reflexive.
 - constructor;try assumption. intros i stored;eapply transitive;[exact(paid i stored)|].
   pose proof(l _ (m _ last))as b;cbn [rename_formula]in b;
   rewrite !Prepared.bill_rename,!rename_term_comp in b;unfold p;cbn [Schedule.params nth];rewrite !rename_term_comp;exact b.
 - pose proof(l _ row)as pr;rewrite Source.pair_ren in pr.
   unfold Prepared.judgment,p,Source.paired,mapped in *;cbn [Schedule.params nth];repeat rewrite rename_term_comp in pr. repeat rewrite rename_term_comp. exact pr.
Qed.
Theorem from_window G ht M b T i v next x Z
 (tower:derives G(ArithmeticTowerSyntax.segment ht M b T))(end_fits:le G(Reserve.following i)ht)
 (first:derives G(digit T b i v))(last:derives G(digit T b(Reserve.following i)next))
 (source:derives G(Source.packet(Children.width v)x))
 (use:forall J f,mv G J f->forall p,
  derives J(digit(rn f T)(rn f b)(Reserve.middle(rn f i))(p 30))->
  prices J p(Children.width(rn f v))->Prepared.bank J p(rn f next)->
  derives J(Prepared.judgment p(act f x))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Reserve.with_middle _ _ _ _ _ _ _ _ _ tower end_fits first last).
 intros J f m mid found _ second.
 pose proof(m _ tower)as sg;rewrite ArithmeticTowerRowSyntax.segment_rename in sg.
 pose proof(m _ first)as start;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in start.
 assert(fits:le G(Reserve.middle i)ht).
 { eapply transitive;[|exact end_fits];unfold Reserve.middle,Reserve.following.
   apply ArithmeticAdditionOrder.right_monotone,ArithmeticExponentLaws.step. }
 pose(room:=ArithmeticSourceWindowBudget.repeated 2048 J _ _ _ _ _ _ _ _ sg (Reserve.first_room J(rn f i))(m _ fits)start found).
 pose proof(m _ source)as src;rewrite Source.packet_ren in src;unfold Children.width in src;rewrite ArithmeticTermTowerBounds.iterate_rename in src.
 eapply(at_middle J (Children.width(rn f v))mid(rn f next)(act f x)_
  (transitive _ _ _ _ (first_bill J(rn f v))room)second src).
 intros I g l p digit_id fields bank row.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (Supply.join _ _ _ _ _ m l)p).
 - pose proof(l _ found)as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in d.
   change(rn g(Reserve.middle(rn f i)))with(Reserve.middle(rn g(rn f i)))in d.
   rewrite !rename_term_comp in d;rewrite digit_id;exact d.
 - unfold Children.width in fields;rewrite ArithmeticTermTowerBounds.iterate_rename,rename_term_comp in fields;exact fields.
 - rewrite rename_term_comp in bank;exact bank.
 - unfold Prepared.judgment,mapped in row |- *;rewrite !rename_term_comp in row;exact row.
Qed.
Print Assumptions first_bill.
Print Assumptions at_middle.
Print Assumptions from_window.
