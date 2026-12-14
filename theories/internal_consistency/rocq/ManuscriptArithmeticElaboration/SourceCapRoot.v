(** Allocate the three finite tables and recover the numeric depth from the
    original typing tree. The head/peak bound is the initial physical code. *)
From ManuscriptArithmeticElaboration Require Export SourceCapInduction.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage TagPackets TagInductionRules.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticOriginalModelExistence
 ArithmeticAdditionCancellation ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticBoundedQuantifierBlocks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation cost:=Workspace.price.
Local Abbreviation scopes:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation env:=SourceCapInduction.env.
Definition depth Q R H W S V D c d:=BEx Q (And(fact(sh R)(Succ(sh Q))Natural[sh d;Var 0])
 (SourceCapPacket.packet(env(sh Q)(sh R)(sh H)(sh W)(sh S)(sh V)(sh D)(sh c))(Var 0)(sh c))).
Definition graph Q R H W S V c d:=BEx(cap(Succ V))(And(DegreeCaps.table(sh V)(sh W)(sh S)(Var 0))
 (depth(sh Q)(sh R)(sh H)(sh W)(sh S)(sh V)(Var 0)(sh c)(sh d))).
Definition original_table Q R H W V c d:=BEx(cap(Succ W))(And(model(sh W)(Var 0)(Succ(sh W)))
 (graph(sh Q)(sh R)(sh H)(sh W)(Var 0)(sh V)(sh c)(sh d))).
Definition raw_width Q:=Add(scopes(ceiling Q))(cost Q).
Definition cap_width Q:=cost(ceiling Q).
Definition packet Q R c d:=BEx(cap(Succ(ceiling Q)))(And(SubjectTags.model(sh(ceiling Q))(Var 0))
 (original_table(sh Q)(sh R)(Var 0)(sh(raw_width Q))(sh(cap_width Q))(sh c)(sh d))).
Local Ltac move_model mv original id:=pose proof(mv _ original)as id;rewrite model_rename in id.
Local Ltac move_tree mv src id:=pose proof(mv _ src)as id;rewrite fact_rename in id;cbn[map]in id;
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in id.
Local Ltac move_tags mv tags id:=pose proof(mv _ tags)as id;rewrite TagInductionRules.model_ren in id.
Local Ltac move_cost mv h id:=pose proof(mv _ h)as id;cbn[rename_formula]in id;unfold Workspace.price in id;
 rewrite ?ArithmeticTermTowerBounds.iterate_rename,?ArithmeticScopeCarrier.scope_limit_rename,?TagPackets.ceiling_ren in id.
Local Ltac opened G W:=match goal with |-derives (?F::?J) _=>pose(mv:=under_block 1 G W F);pose(receipt:=here J F) end.
Lemma measured G Q R H W S V D c d E t A (raw:derives G(model Q R(Succ Q)))
 (src:derives G(fact R(Succ Q)Tree[c;tj d E t A]))
 (models:derives G(SourceCapPacket.resources(env Q R H W S V D c))):derives G(depth Q R H W S V D c d).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(PassDepth.from_tree _ _ _ _ _ _ _ _ raw src)].
 opened G Q. apply and_intro;[exact receipt|].
 move_model mv raw r. move_tree mv src p.
 pose proof(mv _ models)as M;rewrite SourceCapPacket.resources_ren in M.
 exact(SourceCapInduction.from_tree _ _ _ _ _ _ _ _ _ _ _ _ _ _ r M p receipt).
Qed.
Lemma with_cap G Q R H W S V c d E t A (raw:derives G(model Q R(Succ Q)))
 (src:derives G(fact R(Succ Q)Tree[c;tj d E t A]))(tags:derives G(SubjectTags.model(ceiling Q)H))
 (later:derives G(model W S(Succ W)))(scope_room:derives G(Le(scopes(ceiling Q))W))
 (number_room:derives G(Le(cost Q)W))(cap_room:derives G(Le(cost(ceiling Q))V)):
 derives G(graph Q R H W S V c d).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(DegreeCaps.build G V W S)].
 opened G (cap(Succ V)). apply and_intro;[exact receipt|].
 move_model mv raw r. move_tree mv src p. move_model mv later l. move_tags mv tags h.
 move_cost mv scope_room sc. move_cost mv number_room num. move_cost mv cap_room b.
 eapply measured;[exact r|exact p|]. unfold SourceCapPacket.resources,PassScopeStep.resources.
 repeat apply and_intro;first[exact h|exact l|exact sc|exact receipt|exact b|exact num|
 apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 p)].
Qed.
Lemma with_raw G Q R H W V c d E t A (raw:derives G(model Q R(Succ Q)))
 (src:derives G(fact R(Succ Q)Tree[c;tj d E t A]))(tags:derives G(SubjectTags.model(ceiling Q)H))
 (scope_room:derives G(Le(scopes(ceiling Q))W))(number_room:derives G(Le(cost Q)W))
 (cap_room:derives G(Le(cost(ceiling Q))V)):derives G(original_table Q R H W V c d).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(ArithmeticOriginalModelExistence.exists_model G W (Succ W))].
 opened G (cap(Succ W)). apply and_intro;[exact receipt|].
 move_model mv raw r. move_tree mv src p. move_tags mv tags h.
 move_cost mv scope_room sc. move_cost mv number_room num. move_cost mv cap_room b.
 eapply with_cap;[exact r|exact p|exact h|exact receipt|exact sc|exact num|exact b].
Qed.
Theorem from_original G Q R c d E t A (raw:derives G(model Q R(Succ Q)))
 (src:derives G(fact R(Succ Q)Tree[c;tj d E t A])):derives G(packet Q R c d).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(SubjectTags.build_table G(ceiling Q))].
 opened G (cap(Succ(ceiling Q))). apply and_intro;[exact receipt|].
 move_model mv raw r. move_tree mv src p.
 eapply with_raw;[exact r|exact p|lazymatch goal with |-derives ?J _=>change (derives J (SubjectTags.model(ceiling(rn Datatypes.S Q))(Var 0))) end;rewrite <-TagPackets.ceiling_ren;exact receipt| | |].
 all:unfold raw_width,cap_width,Workspace.price,shift_term;cbn[rename_term];
 rewrite ?ArithmeticScopeCarrier.scope_limit_rename,?ArithmeticTermTowerBounds.iterate_rename,?TagPackets.ceiling_ren;
 first[apply ArithmeticAdditionCancellation.extend_right|apply Allocation.include_right|apply reflexive].
Qed.
Print Assumptions measured.
Print Assumptions from_original.
