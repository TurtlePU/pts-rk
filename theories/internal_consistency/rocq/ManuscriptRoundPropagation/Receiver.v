(** Actual model allocation at the sampled source value. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptRoundPropagation Require Export Supply Room Bank.
From ManuscriptPassRounds Require Import RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition installed v R a:=And(Bank.models(Room.records v R a))(DegreeProgram.table(Room.raw v)(Room.raw v)R(a 3)).
Definition with_bank G v Z
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall R a,derives J(installed(rn f v)R a)->
 Bank.small J(Room.records(rn f v)R a)(it 2048(rn f v))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.allocate G(Room.raw v)(Room.widths v));intros J f m R a br raw rows.
 change (rename_term f(Room.raw v)) with (rn f(it 1280 v)) in *;rewrite ArithmeticTermTowerBounds.iterate_rename in raw,br,rows.
 apply(use _ _ m R a).
 - apply and_intro;[apply and_intro;[exact raw|apply and_intro;[|apply and_intro]]|].
   all: first [pose proof(snd(rows 0 ltac:(lia)))as h;change (derives J(TypingProgram.model (rn f(it 1536 v))R(Succ(it 1280(rn f v)))(a 0))) in h;
     rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h|
     pose proof(snd(rows 1 ltac:(lia)))as h;change (derives J(CertificateLabels.model(rn f(it 1792 v))(a 1))) in h;
     rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h|
     pose proof(snd(rows 2 ltac:(lia)))as h;change (derives J(DegreeCaps.table(rn f(it 1792 v))(it 1280(rn f v))R(a 2))) in h;
     rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h|
     pose proof(snd(rows 3 ltac:(lia)))as h;change (derives J(DegreeProgram.table(rn f(it 1280 v))(it 1280(rn f v))R(a 3))) in h;
     rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h].
 - assert(raw_fit:derives J(Le R(it 2048(rn f v))))by(eapply transitive;[exact br|apply Room.size,ArithmeticTermTowerBounds.height_monotone;lia]).
   assert(data:forall j,j<4->derives J(Le(a j)(it 2048(rn f v)))).
   { intros j h;eapply transitive;[exact(fst(rows j h))|];apply Room.size.
     destruct j as [|[|[|[|j]]]];try lia;unfold mapped,Room.widths,fields,Room.raw,Room.six,Room.marks;rewrite ArithmeticTermTowerBounds.iterate_rename;
       apply ArithmeticTermTowerBounds.height_monotone;lia. }
   intros [|[|[|[|[|[|[|[|j]]]]]]]] h;try lia;
     first[exact raw_fit|apply (data 0);lia|apply(data 1);lia|apply(data 2);lia|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
