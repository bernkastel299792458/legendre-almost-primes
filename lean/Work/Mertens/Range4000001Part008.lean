import Mertens.Range4000001Input
namespace DusartWork.Range4000001
open LegendreP2.Primes DusartWork.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
private theorem edge768 : Span 2001 mask 3614893 3616549 3350968164753728 3351002106248172 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714732677817/1000000000000) (2714763007334/1000000000000) (15101030814194/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge769 : Span 2001 mask 3616549 3618137 3351002106248172 3351036343794628 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714763007329/1000000000000) (2714792077526/1000000000000) (15101469810447/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge770 : Span 2001 mask 3618137 3619813 3351036343794628 3351069010714253 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714792077521/1000000000000) (2714822743910/1000000000000) (15101932925012/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge771 : Span 2001 mask 3619813 3621469 3351069010714253 3351103527744259 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714822743905/1000000000000) (2714853029480/1000000000000) (15102390302594/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge772 : Span 2001 mask 3621469 3622897 3351103527744259 3351137719386268 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714853029475/1000000000000) (2714879133445/1000000000000) (15102784539997/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge773 : Span 2001 mask 3622897 3624319 3351137719386268 3351166926161381 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714879133440/1000000000000) (2714905116829/1000000000000) (15103176966556/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge774 : Span 2001 mask 3624319 3625781 3351166926161381 3351196432654848 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714905116824/1000000000000) (2714931819781/1000000000000) (15103580271344/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge775 : Span 2001 mask 3625781 3627167 3351196432654848 3351226237715178 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714931819776/1000000000000) (2714957124019/1000000000000) (15103962460770/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge776 : Span 2001 mask 3627167 3628571 3351226237715178 3351254789741447 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714957124014/1000000000000) (2714982746375/1000000000000) (15104349464826/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge777 : Span 2001 mask 3628571 3629921 3351254789741447 3351283641263113 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2714982746370/1000000000000) (2715007373289/1000000000000) (15104721442921/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge778 : Span 2001 mask 3629921 3631219 3351283641263113 3351311551655031 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715007373284/1000000000000) (2715031042404/1000000000000) (15105078962543/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge779 : Span 2001 mask 3631219 3632557 3351311551655031 3351337901659503 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715031042399/1000000000000) (2715055431481/1000000000000) (15105447365978/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge780 : Span 2001 mask 3632557 3633821 3351337901659503 3351365482276737 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715055431476/1000000000000) (2715078462890/1000000000000) (15105795269711/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge781 : Span 2001 mask 3633821 3635201 3351365482276737 3351391503906226 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715078462885/1000000000000) (2715103598188/1000000000000) (15106174963159/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge782 : Span 2001 mask 3635201 3636593 3351391503906226 3351419683041455 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715103598183/1000000000000) (2715128941750/1000000000000) (15106557812293/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge783 : Span 2001 mask 3636593 3638113 3351419683041455 3351448160149072 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715128941745/1000000000000) (2715156603944/1000000000000) (15106975698603/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge784 : Span 2001 mask 3638113 3639661 3351448160149072 3351479410389934 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715156603939/1000000000000) (2715184763043/1000000000000) (15107401103410/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge785 : Span 2001 mask 3639661 3641191 3351479410389934 3351510956791057 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715184763038/1000000000000) (2715212582166/1000000000000) (15107821383900/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge786 : Span 2001 mask 3641191 3642679 3351510956791057 3351542490322173 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715212582161/1000000000000) (2715239625674/1000000000000) (15108229957919/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge787 : Span 2001 mask 3642679 3644231 3351542490322173 3351572774121187 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715239625669/1000000000000) (2715267819798/1000000000000) (15108655927232/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge788 : Span 2001 mask 3644231 3645823 3351572774121187 3351604589046055 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715267819793/1000000000000) (2715296727276/1000000000000) (15109092686693/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge789 : Span 2001 mask 3645823 3647461 3351604589046055 3351637007984090 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715296727271/1000000000000) (2715326455978/1000000000000) (15109541867069/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge790 : Span 2001 mask 3647461 3649241 3351637007984090 3351670645956692 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715326455973/1000000000000) (2715358745758/1000000000000) (15110029758732/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge791 : Span 2001 mask 3649241 3651127 3351670645956692 3351707043148612 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715358745753/1000000000000) (2715392940095/1000000000000) (15110546445026/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge792 : Span 2001 mask 3651127 3653201 3351707043148612 3351745577616755 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715392940090/1000000000000) (2715430521254/1000000000000) (15111114327535/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge793 : Span 2001 mask 3653201 3655397 3351745577616755 3351787787193178 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715430521249/1000000000000) (2715470288282/1000000000000) (15111715263601/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge794 : Span 2001 mask 3655397 3657341 3351787787193178 3351832436805443 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715470288277/1000000000000) (2715505470633/1000000000000) (15112246938617/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge795 : Span 2001 mask 3657341 3659347 3351832436805443 3351872138482737 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715505470628/1000000000000) (2715541754158/1000000000000) (15112795274162/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge796 : Span 2001 mask 3659347 3661507 3351872138482737 3351913047979758 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715541754153/1000000000000) (2715580799456/1000000000000) (15113385369269/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge797 : Span 2001 mask 3661507 3663547 3351913047979758 3351957007324286 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715580799451/1000000000000) (2715617653028/1000000000000) (15113942361764/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge798 : Span 2001 mask 3663547 3665509 3351957007324286 3351998484479872 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715617653023/1000000000000) (2715653076858/1000000000000) (15114477764972/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge799 : Span 2001 mask 3665509 3667577 3351998484479872 3352038404197462 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 5) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715653076853/1000000000000) (2715690392637/1000000000000) (15115041784010/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge800 : Span 2001 mask 3667577 3669599 3352038404197462 3352080142422229 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715690392632/1000000000000) (2715726856691/1000000000000) (15115592949758/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge801 : Span 2001 mask 3669599 3671561 3352080142422229 3352121244732834 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715726856686/1000000000000) (2715762218254/1000000000000) (15116127470201/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge802 : Span 2001 mask 3671561 3673429 3352121244732834 3352161099424355 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715762218249/1000000000000) (2715795866917/1000000000000) (15116636116241/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge803 : Span 2001 mask 3673429 3675439 3352161099424355 3352199094996516 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715795866912/1000000000000) (2715832053085/1000000000000) (15117183139280/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge804 : Span 2001 mask 3675439 3677209 3352199094996516 3352239827469001 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715832053080/1000000000000) (2715863901052/1000000000000) (15117664598486/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge805 : Span 2001 mask 3677209 3678823 3352239827469001 3352275643273446 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715863901047/1000000000000) (2715892927835/1000000000000) (15118103422032/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge806 : Span 2001 mask 3678823 3680321 3352275643273446 3352308384654056 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715892927830/1000000000000) (2715919856285/1000000000000) (15118510534604/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge807 : Span 2001 mask 3680321 3681967 3352308384654056 3352338664476746 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715919856280/1000000000000) (2715949431752/1000000000000) (15118957678217/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge808 : Span 2001 mask 3681967 3683717 3352338664476746 3352371987596428 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715949431747/1000000000000) (2715980860443/1000000000000) (15119432854734/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge809 : Span 2001 mask 3683717 3685463 3352371987596428 3352407128326259 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2715980860438/1000000000000) (2716012201437/1000000000000) (15119906720220/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge810 : Span 2001 mask 3685463 3687163 3352407128326259 3352442557688728 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716012201432/1000000000000) (2716042701518/1000000000000) (15120367885626/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge811 : Span 2001 mask 3687163 3688849 3352442557688728 3352476749434645 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716042701513/1000000000000) (2716072935617/1000000000000) (15120825043242/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge812 : Span 2001 mask 3688849 3690611 3352476749434645 3352510925432728 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716072935612/1000000000000) (2716104516842/1000000000000) (15121302584968/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge813 : Span 2001 mask 3690611 3692263 3352510925432728 3352546611186360 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716104516837/1000000000000) (2716134111884/1000000000000) (15121750107173/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge814 : Span 2001 mask 3692263 3694039 3352546611186360 3352579840985518 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716134111879/1000000000000) (2716165912604/1000000000000) (15122230997349/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge815 : Span 2001 mask 3694039 3695669 3352579840985518 3352615493613928 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716165912599/1000000000000) (2716195084733/1000000000000) (15122672151459/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge816 : Span 2001 mask 3695669 3697081 3352615493613928 3352648389857089 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716195084728/1000000000000) (2716220344227/1000000000000) (15123054147338/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge817 : Span 2001 mask 3697081 3698663 3352648389857089 3352676705563229 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716220344222/1000000000000) (2716248632665/1000000000000) (15123481960962/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge818 : Span 2001 mask 3698663 3700093 3352676705563229 3352708662379908 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716248632660/1000000000000) (2716274192026/1000000000000) (15123868512436/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge819 : Span 2001 mask 3700093 3701543 3352708662379908 3352737563916179 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716274192021/1000000000000) (2716300098109/1000000000000) (15124260317712/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge820 : Span 2001 mask 3701543 3703013 3352737563916179 3352766758668019 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716300098104/1000000000000) (2716326350476/1000000000000) (15124657370559/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge821 : Span 2001 mask 3703013 3704417 3352766758668019 3352796245848202 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716326350471/1000000000000) (2716351413795/1000000000000) (15125036449407/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge822 : Span 2001 mask 3704417 3705851 3352796245848202 3352824506244880 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716351413790/1000000000000) (2716377002202/1000000000000) (15125423479949/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge823 : Span 2001 mask 3705851 3707461 3352824506244880 3352853058793994 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716377002197/1000000000000) (2716405718590/1000000000000) (15125857833724/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge824 : Span 2001 mask 3707461 3708959 3352853058793994 3352885546649106 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716405718585/1000000000000) (2716432425380/1000000000000) (15126261802221/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge825 : Span 2001 mask 3708959 3710699 3352885546649106 3352915592697601 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716432425375/1000000000000) (2716463432185/1000000000000) (15126730826543/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge826 : Span 2001 mask 3710699 3712327 3352915592697601 3352950478193913 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716463432180/1000000000000) (2716492429117/1000000000000) (15127169461683/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge827 : Span 2001 mask 3712327 3713909 3352950478193913 3352983226570119 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716492429112/1000000000000) (2716520593740/1000000000000) (15127595518712/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge828 : Span 2001 mask 3713909 3715541 3352983226570119 3353014748368281 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716520593735/1000000000000) (2716549635122/1000000000000) (15128034851375/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge829 : Span 2001 mask 3715541 3717127 3353014748368281 3353047468106407 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716549635117/1000000000000) (2716577844909/1000000000000) (15128461616037/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge830 : Span 2001 mask 3717127 3718657 3353047468106407 3353079265666480 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716577844904/1000000000000) (2716605046481/1000000000000) (15128873139562/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge831 : Span 2001 mask 3718657 3720121 3353079265666480 3353109839368185 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716605046476/1000000000000) (2716631063482/1000000000000) (15129266752605/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge832 : Span 2001 mask 3720121 3721559 3353109839368185 3353139190940792 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716631063477/1000000000000) (2716656607810/1000000000000) (15129653224481/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge833 : Span 2001 mask 3721559 3723029 3353139190940792 3353167926136154 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716656607805/1000000000000) (2716682709704/1000000000000) (15130048142244/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge834 : Span 2001 mask 3723029 3724471 3353167926136154 3353197254495442 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716682709699/1000000000000) (2716708303746/1000000000000) (15130435386291/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge835 : Span 2001 mask 3724471 3725899 3353197254495442 3353226269775548 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716708303741/1000000000000) (2716733638894/1000000000000) (15130818722962/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge836 : Span 2001 mask 3725899 3727067 3353226269775548 3353254670353695 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716733638889/1000000000000) (2716754353505/1000000000000) (15131132155227/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge837 : Span 2001 mask 3727067 3728303 3353254670353695 3353277927065912 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716754353500/1000000000000) (2716776266567/1000000000000) (15131463728311/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge838 : Span 2001 mask 3728303 3729437 3353277927065912 3353302686265791 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716776266562/1000000000000) (2716796364460/1000000000000) (15131767841892/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge839 : Span 2001 mask 3729437 3730483 3353302686265791 3353325325382147 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716796364455/1000000000000) (2716814896951/1000000000000) (15132048273856/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge840 : Span 2001 mask 3730483 3731509 3353325325382147 3353346147625864 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716814896946/1000000000000) (2716833069713/1000000000000) (15132323267452/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge841 : Span 2001 mask 3731509 3732439 3353346147625864 3353366662647737 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716833069708/1000000000000) (2716849537496/1000000000000) (15132572465331/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge842 : Span 2001 mask 3732439 3733399 3353366662647737 3353385061024846 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716849537491/1000000000000) (2716866531911/1000000000000) (15132829636731/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge843 : Span 2001 mask 3733399 3734501 3353385061024846 3353404359029326 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716866531906/1000000000000) (2716886034341/1000000000000) (15133124766555/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge844 : Span 2001 mask 3734501 3735601 3353404359029326 3353426364134870 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716886034336/1000000000000) (2716905495258/1000000000000) (15133419273915/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge845 : Span 2001 mask 3735601 3736591 3353426364134870 3353448061941282 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716905495253/1000000000000) (2716923004862/1000000000000) (15133684256401/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge846 : Span 2001 mask 3736591 3737609 3353448061941282 3353467946240204 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716923004857/1000000000000) (2716941004529/1000000000000) (15133956660138/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge847 : Span 2001 mask 3737609 3738583 3353467946240204 3353488126474258 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716941004524/1000000000000) (2716958221323/1000000000000) (15134217220596/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge848 : Span 2001 mask 3738583 3739613 3353488126474258 3353507397737078 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716958221318/1000000000000) (2716976422793/1000000000000) (15134492688103/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge849 : Span 2001 mask 3739613 3740809 3353507397737078 3353527867525808 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716976422788/1000000000000) (2716997550999/1000000000000) (15134812456162/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge850 : Span 2001 mask 3740809 3742009 3353527867525808 3353551640959562 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2716997550994/1000000000000) (2717018742632/1000000000000) (15135133190947/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge851 : Span 2001 mask 3742009 3743263 3353551640959562 3353575707650343 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717018742627/1000000000000) (2717040880148/1000000000000) (15135468248914/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge852 : Span 2001 mask 3743263 3744551 3353575707650343 3353600668392399 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717040880143/1000000000000) (2717063609655/1000000000000) (15135812274557/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge853 : Span 2001 mask 3744551 3745897 3353600668392399 3353626221140740 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717063609650/1000000000000) (2717087353792/1000000000000) (15136171665615/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge854 : Span 2001 mask 3745897 3747307 3353626221140740 3353652967130790 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717087353787/1000000000000) (2717112217169/1000000000000) (15136548006635/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge855 : Span 2001 mask 3747307 3748669 3353652967130790 3353680904257310 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717112217164/1000000000000) (2717136224665/1000000000000) (15136911401612/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge856 : Span 2001 mask 3748669 3749951 3353680904257310 3353707931135112 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717136224660/1000000000000) (2717158813535/1000000000000) (15137253331197/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge857 : Span 2001 mask 3749951 3751177 3353707931135112 3353733147819544 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717158813530/1000000000000) (2717180407984/1000000000000) (15137580215370/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge858 : Span 2001 mask 3751177 3752317 3353733147819544 3353757456160033 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717180407979/1000000000000) (2717200480901/1000000000000) (15137884073815/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge859 : Span 2001 mask 3752317 3753419 3353757456160033 3353780256959109 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717200480896/1000000000000) (2717219878542/1000000000000) (15138177715906/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge860 : Span 2001 mask 3753419 3754403 3353780256959109 3353802151596512 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 3) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717219878537/1000000000000) (2717237193992/1000000000000) (15138439842527/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge861 : Span 2001 mask 3754403 3755513 3353802151596512 3353821641295480 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717237193987/1000000000000) (2717256720857/1000000000000) (15138735451694/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge862 : Span 2001 mask 3755513 3756581 3353821641295480 3353843523413811 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717256720852/1000000000000) (2717275503061/1000000000000) (15139019793186/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

private theorem edge863 : Span 2001 mask 3756581 3757660 3353843523413811 3353864800201112 := by
  apply Grid.edge (by decide) maskEq (by decide) (Grid.quickCheck (W := 30030) (d := 4) (by decide) maskEq (by decide) (by decide) (by decide +kernel)) (2717275503056/1000000000000) (2717294472935/1000000000000) (15139306981209/1000000000000)
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · apply le_of_lt; push_cast; interval_cert 64 24
  · decide +kernel

theorem part008 : Span 2001 mask 3614893 3757660 3350968164753728 3353864800201112 :=
  (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge768 (Grid.join edge769 edge770)) (Grid.join edge771 (Grid.join edge772 edge773))) (Grid.join (Grid.join edge774 (Grid.join edge775 edge776)) (Grid.join edge777 (Grid.join edge778 edge779)))) (Grid.join (Grid.join (Grid.join edge780 (Grid.join edge781 edge782)) (Grid.join edge783 (Grid.join edge784 edge785))) (Grid.join (Grid.join edge786 (Grid.join edge787 edge788)) (Grid.join edge789 (Grid.join edge790 edge791))))) (Grid.join (Grid.join (Grid.join (Grid.join edge792 (Grid.join edge793 edge794)) (Grid.join edge795 (Grid.join edge796 edge797))) (Grid.join (Grid.join edge798 (Grid.join edge799 edge800)) (Grid.join edge801 (Grid.join edge802 edge803)))) (Grid.join (Grid.join (Grid.join edge804 (Grid.join edge805 edge806)) (Grid.join edge807 (Grid.join edge808 edge809))) (Grid.join (Grid.join edge810 (Grid.join edge811 edge812)) (Grid.join edge813 (Grid.join edge814 edge815)))))) (Grid.join (Grid.join (Grid.join (Grid.join (Grid.join edge816 (Grid.join edge817 edge818)) (Grid.join edge819 (Grid.join edge820 edge821))) (Grid.join (Grid.join edge822 (Grid.join edge823 edge824)) (Grid.join edge825 (Grid.join edge826 edge827)))) (Grid.join (Grid.join (Grid.join edge828 (Grid.join edge829 edge830)) (Grid.join edge831 (Grid.join edge832 edge833))) (Grid.join (Grid.join edge834 (Grid.join edge835 edge836)) (Grid.join edge837 (Grid.join edge838 edge839))))) (Grid.join (Grid.join (Grid.join (Grid.join edge840 (Grid.join edge841 edge842)) (Grid.join edge843 (Grid.join edge844 edge845))) (Grid.join (Grid.join edge846 (Grid.join edge847 edge848)) (Grid.join edge849 (Grid.join edge850 edge851)))) (Grid.join (Grid.join (Grid.join edge852 (Grid.join edge853 edge854)) (Grid.join edge855 (Grid.join edge856 edge857))) (Grid.join (Grid.join edge858 (Grid.join edge859 edge860)) (Grid.join edge861 (Grid.join edge862 edge863)))))))
end DusartWork.Range4000001
