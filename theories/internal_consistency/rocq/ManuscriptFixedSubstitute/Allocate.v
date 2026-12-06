(** Allocate all seven original tables and the two relative tables inside
    EA at the heights used by the fixed donor and the substitution proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticLogicalDeductions
 ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticInductionSyntax.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptErasureSubstitute Require OperandDonor.
From ManuscriptFixedSubstitute Require Import Prices Receiver Provider.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cap w:=(ArithmeticFiniteSetActions.capacity(Succ w)).
Definition certified z i r:=And(Le r(cap(it i z)))(model(it i z)r(Succ(it i z))).
Lemma certified_ren z i r f:rename_formula f(certified z i r)=certified(rn f z)i(rn f r).
Proof. unfold certified;cbn[rename_formula];rewrite model_rename;change
 (And(Le(rn f r)(cap(rn f(it i z))))(model(rn f(it i z))(rn f r)(Succ(rn f(it i z)))) = And(Le(rn f r)(cap(it i(rn f z))))(model(it i(rn f z))(rn f r)(Succ(it i(rn f z)))));rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition cons0 t (a:nat->term)i:=match i with 0=>t|S j=>a j end.
Lemma originals count G z (level:nat->nat) Z
 (use:forall J f r,moves G J f->(forall i,i<count->derives J(certified(rn f z)(level i)(r i)))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 revert G z level Z use;induction count as [|count ih];intros G z level Z use.
 - pose proof(use G(fun j=>j)(fun _=>Zero)ltac:(intros A p;rewrite ArithmeticInductionSyntax.rename_identity;exact p)
   ltac:(intros;lia))as c;rewrite ArithmeticInductionSyntax.rename_identity in c;exact c.
 - eapply(OperandDonor.with_raw G(it(level 0)z));intros J f h mv bound raw.
   assert(c:derives J(certified(rn f z)(level 0)h)).
   { unfold certified;rewrite <-ArithmeticTermTowerBounds.iterate_rename;exact(and_intro _ _ _ bound raw). }
   eapply(ih J(rn f z)(fun i=>level(S i)));intros I g rest mg evidence.
   rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(use I(fun j=>g(f j))(cons0(rn g h)rest)(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg)).
   intros [|i] lt;cbn[cons0].
   + pose proof(mg _ c)as v;rewrite certified_ren,ArithmeticEquality.rename_term_comp in v;exact v.
   + pose proof(evidence i ltac:(lia))as v;rewrite ArithmeticEquality.rename_term_comp in v;exact v.
Qed.
Definition relative G V W R Z (use:forall J f H,moves G J f->derives J(Le H(cap(rn f V)))->
 derives J(TypingProgram.model(rn f V)(rn f R)(Succ(rn f W))H)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact(TypingProgram.build G V R(Succ W))|].
 apply(use _ S(Var 0));[intros A p;apply under,renaming,p|eapply and_left;apply here|eapply and_right;apply here]. Qed.
Definition two G A P B W R Z (use:forall J f K L,moves G J f->
 derives J(Le K(cap(rn f A)))->derives J(TypingProgram.model(rn f A)(rn f P)(Succ(rn f A))K)->
 derives J(Le L(cap(rn f B)))->derives J(TypingProgram.model(rn f B)(rn f R)(Succ(rn f W))L)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(relative G A A P);intros J f K mv capK src.
 eapply(relative J(rn f B)(rn f W)(rn f R));intros I g L mg capL dst.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ src)as s;rewrite model_ren in s;cbn[rename_term]in s.
 pose proof(mg _ capK)as k;change(derives I(Le(rn g K)(cap(rn g(rn f A)))))in k.
 repeat rewrite ArithmeticEquality.rename_term_comp in s;repeat rewrite ArithmeticEquality.rename_term_comp in k;
 repeat rewrite ArithmeticEquality.rename_term_comp in capL;repeat rewrite ArithmeticEquality.rename_term_comp in dst.
 exact(use I(fun i=>g(f i))(rn g K)L(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg)k s capL dst).
Qed.
Definition stages j:=nth j[donor;seed;answer;base;scopes;shifts;raw]0.
Definition registers (r:nat->term) K L j:=nth j[r 2;L;r 3;r 4;r 5;r 6;r 1;K;r 0]Zero.
Theorem with_tables G z V H W R Z (raw0:derives G(model W R(Succ W)))(six0:derives G(TypingProgram.model V R(Succ W)H))
 (use:forall J f q,moves G J f->tables J(rn f z)(rn f V)(rn f H)(rn f W)(rn f R)q->
 (forall i,i<9->derives J(Le(q i)(it storage(rn f z))))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(originals 7 G z stages);intros J f r mv rows.
 eapply(two J(it donor(rn f z))(r 0)(it six(rn f z))(it raw(rn f z))(r 6));intros I g K L mg bK donor0 bL out.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun j=>g(f j));pose(m:=ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg).
 pose(rr:=fun j=>rn g(r j));pose(q:=registers rr K L).
 assert(cert:forall j,j<7->derives I(certified(rn fg z)(stages j)(rr j))).
 { intros j j7;pose proof(mg _ (rows j j7))as c;rewrite certified_ren,ArithmeticEquality.rename_term_comp in c;exact c. }
 pose proof(m _ raw0)as orig;rewrite model_rename in orig.
 pose proof(m _ six0)as sj;rewrite model_ren in sj.
 repeat rewrite ArithmeticTermTowerBounds.iterate_rename in donor0;repeat rewrite ArithmeticEquality.rename_term_comp in donor0.
 repeat rewrite ArithmeticTermTowerBounds.iterate_rename in out;repeat rewrite ArithmeticEquality.rename_term_comp in out.
 repeat rewrite ArithmeticTermTowerBounds.iterate_rename in bK;repeat rewrite ArithmeticEquality.rename_term_comp in bK.
 repeat rewrite ArithmeticTermTowerBounds.iterate_rename in bL;repeat rewrite ArithmeticEquality.rename_term_comp in bL.
 apply(use I fg q m).
 - constructor.
   + exact orig.
   + exact sj.
   + exact(and_right _ _ _(cert 2 ltac:(lia))).
   + exact out.
   + exact(and_right _ _ _(cert 3 ltac:(lia))).
   + exact(and_right _ _ _(cert 4 ltac:(lia))).
   + exact(and_right _ _ _(cert 5 ltac:(lia))).
   + exact(and_right _ _ _(cert 6 ltac:(lia))).
   + exact(and_right _ _ _(cert 1 ltac:(lia))).
   + exact donor0.
   + exact(and_right _ _ _(cert 0 ltac:(lia))).
 - assert(carrier:forall j,j<7->stages j<=six).
   { intros [|[|[|[|[|[|[|j]]]]]]] hj;cbn[stages nth];unfold donor,seed,answer,base,scopes,shifts,raw,six;lia. }
   assert(cost:forall j,j<7->derives I(Le(rr j)(it storage(rn fg z)))).
   { intros j lt;exact(transitive _ _ _ _ (and_left _ _ _(cert j lt))
       (table_price _ _ _ (ArithmeticTermTowerBounds.height_monotone _ _ (carrier j lt)_ _))). }
   pose(donor_fee:=table_price I (rn fg z)(it donor(rn fg z))(ArithmeticTermTowerBounds.height_monotone donor six ltac:(vm_compute;lia)_ _)).
   intros [|[|[|[|[|[|[|[|[|i]]]]]]]]] i9;cbn[q registers nth].
   + exact(cost 2 ltac:(lia)).
   + exact(transitive _ _ _ _ bL(table_price _ _ _ (reflexive _ _))).
   + exact(cost 3 ltac:(lia)).
   + exact(cost 4 ltac:(lia)).
   + exact(cost 5 ltac:(lia)).
   + exact(cost 6 ltac:(lia)).
   + exact(cost 1 ltac:(lia)).
   + exact(transitive _ _ _ _ bK donor_fee).
   + exact(cost 0 ltac:(lia)).
   + exfalso;lia.
Qed.
Print Assumptions with_tables.
