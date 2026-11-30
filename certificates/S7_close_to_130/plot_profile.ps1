param([switch]$Replay)
# Render the model or the separate interval replay using the .NET charting library.
Add-Type -AssemblyName System.Windows.Forms.DataVisualization
Add-Type -AssemblyName System.Drawing
$chart = New-Object System.Windows.Forms.DataVisualization.Charting.Chart
$chart.Width = 1080
$chart.Height = 710
$chart.BackColor = [Drawing.Color]::White
foreach ($entry in @(@('level',7,33,'Selected Greaves level'),@('money',45,43,'Normalized amount'))) {
    $area = $chart.ChartAreas.Add([string]$entry[0])
    $area.Position = New-Object System.Windows.Forms.DataVisualization.Charting.ElementPosition(3,$entry[1],93,$entry[2])
    $area.AxisX.Minimum = 130
    $area.AxisX.Maximum = 468
    $area.AxisX.Interval = 40
    $area.AxisX.Title = 'L = log(x)'
    $area.AxisY.Title = $entry[3]
    foreach ($axis in @($area.AxisX,$area.AxisY)) {
        $axis.MajorGrid.LineColor = [Drawing.ColorTranslator]::FromHtml('#e1e8ec')
        $axis.LineColor = [Drawing.ColorTranslator]::FromHtml('#626d79')
        $axis.TitleFont = New-Object Drawing.Font('Segoe UI',11)
        $axis.LabelStyle.Font = New-Object Drawing.Font('Segoe UI',10)
        $axis.IsMarginVisible = $false
    }
}
$chart.ChartAreas['level'].AxisY.Minimum = 0.508
$chart.ChartAreas['level'].AxisY.Maximum = 0.532
$chart.ChartAreas['level'].AxisY.Interval = 0.004
$chart.ChartAreas['level'].AxisY.LabelStyle.Format = '0.000'
$chart.ChartAreas['money'].AxisY.LabelStyle.Format = '0.00'
$chart.ChartAreas['money'].AxisY.Minimum = -0.12
$chart.ChartAreas['money'].AxisY.Maximum = 0.10
$chart.ChartAreas['money'].AxisY.Interval = 0.04
$chart.ChartAreas['money'].AxisY.Title = 'Units of h / log D'
$legend = $chart.Legends.Add('Key')
$legend.Docking = 'Bottom'
$legend.Alignment = 'Center'
$legend.Font = New-Object Drawing.Font('Segoe UI',11)
$caption = if ($Replay) { 'Greaves level and budget on eleven verified unit intervals' } else { 'Greaves level and budget in the floating parameter search' }
$title = $chart.Titles.Add($caption)
$title.Font = New-Object Drawing.Font('Segoe UI Semibold',18)
function Add-Line($label,$area,$color,$symbol) {
    $line = $chart.Series.Add($label)
    $line.ChartArea = $area
    $line.ChartType = 'Line'
    $line.BorderWidth = 3
    $line.MarkerStyle = $symbol
    $line.MarkerSize = 7
    $line.Color = [Drawing.ColorTranslator]::FromHtml($color)
    return $line
}
$level = Add-Line 'Greaves level' 'level' '#255876' 'Circle'
$roomLabel = if ($Replay) { 'Budget after fixed charges' } else { 'Net main term' }
$costLabel = if ($Replay) { 'Remaining charge' } else { 'Remainder charge' }
$room  = Add-Line $roomLabel 'money' '#117a65' 'Circle'
$cost  = Add-Line $costLabel 'money' '#b04b27' 'Triangle'
$net   = Add-Line 'Margin after charge' 'money' '#3f5285' 'Square'
if ($Replay) {
    $rows = Import-Csv -LiteralPath (Join-Path $PSScriptRoot 'sampled_levels.csv') | Where-Object best_in_group -EQ '1'
    function Midpoint([string]$ball) {
        return [double]($ball.TrimStart('[').Split(' ')[0])
    }
    foreach ($row in $rows) {
        $x = [double]$row.L
        [void]$level.Points.AddXY($x,[double]$row.tau)
        [void]$room.Points.AddXY($x,(Midpoint $row.room))
        [void]$cost.Points.AddXY($x,(Midpoint $row.fee))
        [void]$net.Points.AddXY($x,(Midpoint $row.net))
    }
    $filename = 'sampled_profile.png'
} else {
    $data = Import-Csv -LiteralPath (Join-Path $PSScriptRoot 'mixed_profile.csv')
    foreach ($group in ($data | Group-Object L | Sort-Object { [int]$_.Name })) {
        $row = $group.Group | Sort-Object { [double]$_.net } -Descending | Select-Object -First 1
        $x = [double]$row.L
        [void]$level.Points.AddXY($x,[double]$row.tau)
        [void]$room.Points.AddXY($x,[double]$row.net_main)
        [void]$cost.Points.AddXY($x,[double]$row.remainder)
        [void]$net.Points.AddXY($x,[double]$row.net)
    }
    $filename = 'level_profile.png'
}
$chart.SaveImage((Join-Path $PSScriptRoot $filename),'Png')
$chart.Dispose()
