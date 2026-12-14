From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget CompactRecords RAMPlacement.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryLookup RadixOrdinaryGuardMath RadixOrdinaryRecords RadixOrdinaryMaterialRun RadixOrdinaryExprRun RadixOrdinaryCompare RadixPositionTable RadixPositionScan RadixPoolPad RadixOperandForest RadixAddressed RadixArgumentSites RadixArgumentLayout RadixOrdinaryBudget RadixOrdinaryNames RadixOrdinaryForest RadixOrdinaryDirectory RadixInternBank RadixInternKeys RadixSpanBank RadixBackendIndexed OccurrenceViews.
Import ListNotations.
Set Implicit Arguments.
Definition cap f ts:=length(RadixInternBank.source ts)+1<2^f.
Definition safe f ts:=Forall(fun z=>token_word z<2^f)(RadixInternBank.source ts).
Lemma count ts:length(RadixSpanBank.sites 0 ts)=length(RadixInternBank.source ts).
Proof. apply RadixPositionTable.token_count. Qed.
Lemma row_bound f ts p v:safe f ts->cap f ts->In(v,p)(RadixSpanBank.sites 0 ts)->p+size v<2^f.
Proof. intros Safe Cap At;destruct(@RadixOrdinaryRecords.placed_bank f ts v p Safe ltac:(unfold cap in Cap;lia)At)as[q P];pose proof(@located_size (map RadixBackendIndexed.decoded(RadixOrdinaryRecords.bank f ts))p(raw_node v)(ex_intro _ q P))as B;rewrite RadixOrdinaryRecords.tree_count,length_map in B;unfold RadixOrdinaryRecords.bank in B;rewrite length_map,count in B;unfold cap in Cap;lia. Qed.
Lemma root_in v p:In(v,p)(OccurrenceViews.roots v p). Proof. destruct v;left;reflexivity. Qed.
Lemma tree_children v:forall j k op a b,In(ClosedTarget.node op a b,k)(OccurrenceViews.roots v j)->
 In(a,S k)(OccurrenceViews.roots v j)/\In(b,S k+size a)(OccurrenceViews.roots v j).
Proof. induction v;intros j k0 op a b H;cbn [OccurrenceViews.roots]in H;destruct H as[Root|Down];try discriminate;try contradiction.
 - injection Root as <- <- <- <-;split;right;apply in_or_app;[left|right];apply root_in.
 - apply in_app_or in Down as[Down|Down];[destruct(IHv1 _ _ _ _ _ Down)as[L R]|destruct(IHv2 _ _ _ _ _ Down)as[L R]];split;right;apply in_or_app;auto. Qed.
Lemma forest_children ts p op a b:In(ClosedTarget.node op a b,p)(RadixSpanBank.sites 0 ts)->In(a,S p)(RadixSpanBank.sites 0 ts)/\In(b,S p+size a)(RadixSpanBank.sites 0 ts).
Proof. unfold RadixSpanBank.sites;intro H;apply in_flat_map in H as[[t j][At Below]];destruct(@tree_children t j p op a b Below)as[L R];split;apply in_flat_map;exists(t,j);auto. Qed.
Lemma at_site ts p v:In(v,p)(RadixSpanBank.sites 0 ts)->nth_error(RadixSpanBank.sites 0 ts)p=Some(v,p).
Proof. intro In0;apply In_nth_error in In0 as[i At];pose proof(RadixPositionTable.forest_positions ts 0)as E;apply(f_equal(fun l=>nth_error l i))in E;rewrite nth_error_map,At,nth_error_seq in E;
 destruct(i<?length(RadixDepthForest.text ts));cbn in E;try discriminate;injection E as ->;exact At. Qed.
Definition item w f rs p v j:=RadixOrdinaryExprRun.Row(digits w p)(digits f j)(digits f(j+size(AdaptiveMarker.embed v)))(RadixClassGroups.name f rs(AdaptiveMarker.embed v))(RadixArgumentSites.flag(AdaptiveMarker.embed v)).
Lemma live_closed w f rs p v j:RadixOrdinaryExprRun.closed(item w f rs p v j)=true<->ClosedTarget.closed 0 v.
Proof. change(RadixArgumentSites.flag(AdaptiveMarker.embed v)=true<->ClosedTarget.closed 0 v);unfold RadixArgumentSites.flag;rewrite RadixArgumentSites.embedded_depth,Nat.eqb_eq,<-RadixAddressed.required_exact;lia. Qed.
Lemma measured w f rs p v j:j+size(AdaptiveMarker.embed v)<2^f->length(RadixOrdinaryExprRun.extent(item w f rs p v j))=f /\number(RadixOrdinaryExprRun.extent(item w f rs p v j))=size v.
Proof. intro Cap;unfold item,RadixOrdinaryExprRun.extent;cbn[RadixOrdinaryExprRun.end_ RadixOrdinaryExprRun.start];assert(E:length(digits f(j+size(AdaptiveMarker.embed v)))=length(digits f j))by(now rewrite !digits_length).
 destruct(@RadixOrdinaryPointRun.measured _ _ E ltac:(rewrite !digits_number by lia;lia))as[Width Num];rewrite digits_length in Width;rewrite !digits_number in Num by lia;rewrite AdaptiveMarker.size_embed in Num at 2;split;[exact Width|rewrite Num;lia]. Qed.
Lemma described w f rs ts p v j:safe f ts->cap f ts->nth_error(RadixSpanBank.sites 0 ts)j=Some(AdaptiveMarker.embed v,j)->
 RadixOrdinaryMaterialRun.describes f(RadixOrdinaryRecords.bank f ts)(RadixOrdinaryExprRun.material(RadixOrdinaryExprRun.One(item w f rs p v j)))(AdaptiveMarker.embed v).
Proof. intros Safe Cap Here;pose proof(nth_error_In _ _ Here)as At;pose proof(@row_bound f ts j _ Safe Cap At)as B;apply RadixOrdinaryMaterialRun.Placed;[apply digits_length|cbn[RadixOrdinaryExprRun.start item];rewrite digits_number by lia;eapply RadixOrdinaryRecords.placed_bank;[exact Safe|unfold cap in Cap;lia|exact At]]. Qed.
Theorem resolve xs w lib x rs m ids p v:let k:=S(S(S w))in let f:=S(S k)in let ts:=RadixOrdinaryLookup.trees lib x in let origins:=RadixOrdinaryDirectory.database k x lib in let slots:=RadixPositionTable.position_db f rs ts in
 RadixOperandForest.logical x=library_node lib->placed xs 0(RadixOperandForest.logical x)->RadixArgumentLayout.legal_file lib->2*RadixOrdinaryForest.count x<=2^k->p<2^w->
 safe f ts->cap f ts->RadixInternKeys.valid f m rs->RadixOrdinaryLookup.faithful ts f rs ids->RadixOrdinaryLookup.operand xs lib x p v->
 exists j,let a:=item w f rs p v j in
 nth_error(RadixSpanBank.sites 0 ts)j=Some(AdaptiveMarker.embed v,j) /\nth_error ids j=Some(RadixOrdinaryExprRun.identity a) /\RadixOrdinaryExprRun.present w f origins slots a.
Proof. intros k f ts origins slots Eq File Legal K P Safe Cap Valid All Operand;
 destruct(@RadixOrdinaryLookup.resolve xs k lib x rs p v Eq File Legal K Operand)as[j [Site Present]];
 fold ts in Site,Present;fold f origins slots in Present;pose proof(@RadixOrdinaryLookup.indexed f m rs ts ids j _ Valid All Site)as[Id Full];
 pose proof(@row_bound f ts j _ Safe Cap (nth_error_In _ _ Site))as Bound;
 exists j;cbv zeta;split;[exact Site|];split;[exact Id|];unfold RadixOrdinaryCompare.present in Present;destruct Present as[Fit[Width[Read Data]]];
 unfold RadixOrdinaryExprRun.present,item;cbn[RadixOrdinaryExprRun.raw RadixOrdinaryExprRun.start RadixOrdinaryExprRun.end_ RadixOrdinaryExprRun.closed RadixOrdinaryExprRun.identity];
 unfold RadixOrdinaryPointRun.bits;rewrite RadixPoolPad.number_pad by exact P;
 destruct Full as[_[_ F]];repeat split;try assumption;try apply digits_length;rewrite !digits_number by lia;lia. Qed.
Print Assumptions resolve.
