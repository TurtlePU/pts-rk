(** Pass the tag of the chosen shifted key to the measured cut itself.
    Compare its actual result with the independently selected right body. *)
From Stdlib Require Import List.
From ManuscriptAdjacentTransport Require Cancel.
From ManuscriptAnnotatedRetag Require Cut.
From ManuscriptFinalBeta Require Right.
From ManuscriptMeasuredRoot Require Start Intake.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFormationGraph Require CutCredit.
From ManuscriptFundedBoard Require Three Board.
From ManuscriptFullCutObserver Require Tables Schema.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptChangedDomain Require Newest.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation one := (Succ Zero).

Theorem at_seed {G W R V H a cu hu cb hb q kind payload}
 (D:Intake.data G W R V H a cu hu cb hb q kind payload)
 cap S T K seed hs middle next offsets checker uf um raised marks
 (e:=Cut.board W R cap cu hu a S T K middle next offsets checker)(E:=Planning.board e)
 (models:derives G(Three.models(Start.raw_width W cap)(Start.depth_width W cap)(Board.U W)S T K))
 (old:le G V(e 0))(paid:le G(CutCredit.cut hs hu hb)cap)(observers:derives G(Tables.bank e))
 (argtag:derives G(Schema.tag E true cu uf um))(bodytag:derives G(Schema.tag E true cb raised marks))
 (ctx:derives G(row W R Tree[seed;cj(a 0)(a 1)]))(height:derives G(Depth.tree V H seed hs))
 t tags out (trace:Agreement.trace G t tags)(rw:le G(E 5)(t 0))(sw:le G(E 3)(t 18))(clock:le G cap(t 8))
 (dn:derives G(row(t 0)(t 1)Natural[a 0;a 2]))
 (chosen:Agreement.occurrence G t tags(a 0)(a 1)(a 8)out)
 B L M c d C x A n full labels X graph
 (src:derives G(raw B L))(tagger:derives G(SubjectTags.model(Storage.ceiling B)M))
 (tree:derives G(row B L Tree[c;tj d C x A]))(level:derives G(row B L Natural[d;Succ n]))
 (tag:derives G(SubjectTags.row(Storage.ceiling B)M c full labels))
 (mixed:derives G(ArithmeticOffsetShiftProgram.model X R(Succ W)graph(Succ X)))
 (edge:derives G(ArithmeticOffsetShiftProgram.fact graph(Succ X)one one full raised))
 (fresh:derives G(Eq uf Newest.fresh)):
 derives G(Eq out full).
Proof.
 pose(ans:=Cut.at_seed D cap S T K seed hs middle next offsets checker uf um raised marks
   models old paid observers argtag bodytag ctx height).
 pose(sub:=Right.align G t tags E (a 8)(a 9)(a 2)(CutCredit.cut hs hu hb)uf raised out
   trace(and_left _ _ _ models)(and_left _ _ _(and_right _ _ _ models))rw sw
   (transitive _ _ _ _ paid clock)dn ans chosen).
 eapply(Cancel.from_offset G B L M W R X graph(E 25)(E 26)c d C x A n full labels raised out);
   try first[exact src|exact tagger|exact(Intake.raw D)|exact mixed|exact(Tables.raw _ _ observers)|
   exact tree|exact level|exact tag|exact edge].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact fresh|apply eq_reflexivity|apply eq_reflexivity|exact sub].
Qed.
Print Assumptions at_seed.
