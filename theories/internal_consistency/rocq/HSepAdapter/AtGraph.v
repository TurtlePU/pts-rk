(** Consume the two hierarchy laws in the common world while the caller
    supplies its own named environment for the literal source formula. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Theories.
From TableHierarchy Require Check Language.
From ModelQuery Require Import Physical World Syntax Encode.
From ModelData Require Slice QuerySeparation.
From HSepAdapter Require Parameters Trace Named Graph Spine Writer.
Import ListNotations FirstOrder FunctionalSyntax.
Module Lang := TableHierarchy.Language.
Local Abbreviation r := Named.reg.
Theorem at_parameters w s a p f env
 (frame:Named.fields w s)(laws:Graph.valid w)
 (physical:proves w(literal w Physical.certificate))(slices:proves w(literal w Slice.validator))
 (language:Theories.term_wf Theories.TH a=true)(fresh:forall i,env i<f)
 (fits:forall i,proves w(cap w 0(s(r(env i)))))
 (width:room w(Parameters.budget p f env)) :
 proves w(Named.atom s(Lang.interpret(Theories.separation_formula a p)f env)).
Proof.
 destruct(Spine.classified a language)as [m [i ->]].
 apply(Trace.choose m w (s(r(env i))) _ laws (fits i)). intros j g value amount path.
 rewrite Named.atom_move.
 set(v:=Named.moved g s). pose proof(Named.fields_move g s frame)as new.
 assert(allowed:forall k,proves j(cap j 0(v(r(env k))))) by (intro k;apply Graph.cap_move,fits).
 apply(Writer.from_value j v m i p f env value fresh new (Graph.moved g laws) (allowed i) path).
 apply QuerySeparation.run;[exact(keep g _ physical)|exact(keep g _ slices)| | | |exact amount].
 - unfold Parameters.params;rewrite length_map;apply Parameters.scoped.
 - unfold Parameters.params;rewrite length_map;exact(room_move g _ width).
 - intros t hit;apply in_map_iff in hit as [z[<- hz]].
   destruct(Parameters.old_name p f env z hz)as [u ->];apply allowed.
Qed.
Print Assumptions at_parameters.
